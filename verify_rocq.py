#!/usr/bin/env python3
"""Compile fresh source copies, audit assumptions, then run the Rocq kernel checker."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-driver", action="store_true")
    parser.add_argument("--rocq", default=shutil.which("rocq") or str(
        Path.home() / ".opam/rocq-9.1/bin/rocq"))
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    output = Path(tempfile.mkdtemp(prefix="ctl-rocq-verify-"))
    clean = output / "sources"
    clean.mkdir()
    print(f"Verification directory: {output}", flush=True)
    modules = "utils nnf closure seqt semantics fml ptree proper size unravel hintikka traverse au_choice rules prune".split()
    if args.with_driver:
        modules.append("tableau")
    hashes = []
    for module in modules:
        filename = module + ".v"
        shutil.copy2(source / filename, clean / filename)
        hashes.append(hashlib.sha256((clean / filename).read_bytes()).hexdigest() + "  " + filename)
    (output / "source-sha256.txt").write_text("\n".join(hashes) + "\n")

    def run(label, arguments):
        result = subprocess.run([args.rocq, *arguments], cwd=clean,
                                capture_output=True, text=True)
        (output / (label + ".log")).write_text(result.stdout + result.stderr)
        print(f"{label}: {result.returncode}", flush=True)
        if result.returncode:
            print(result.stdout + result.stderr, flush=True)
            raise SystemExit(result.returncode)
        return result.stdout

    print(run("version", ["--version"]), flush=True)
    compile_args = ["compile", "-w", "-deprecated-missing-stdlib", "-R", ".", "LTLTab"]
    for module in modules:
        run(module, [*compile_args, module + ".v"])

    names = [
        "au_fulfilment", "eu_fulfilment", "model_existence",
        "au_bad_traverse_to_state", "au_bad_step",
        "ctl_dependent_choice", "au_dc_paths", "au_marked_child_unsatisfiable",
        "au_marked_parent_unsatisfiable", "covered_marked_closes",
        "execute_rule_dc", "execute_initial_rule_dc",
        "postponed_tree_rejected_by_coverage", "covered_loop_state_rule_returns_open",
        "request_children_decrease", "initial_empty_global_tree",
    ]
    imports = "nnf semantics proper unravel hintikka traverse au_choice rules prune"
    if args.with_driver:
        imports += " tableau"
        names += ["tableau", "tableau_open", "completeness", "soundness", "correctness",
                  "fml_correctness", "ltree_from_G"]
    audit = f"From LTLTab Require Import {imports}.\n"
    audit += "\n".join(f"Check {name}.\nPrint Assumptions {name}." for name in names)
    (clean / "Verification.v").write_text(audit + "\n")
    print(run("assumptions", [*compile_args, "Verification.v"]), flush=True)
    run("kernel-check", ["check", "-silent", "-R", ".", "LTLTab",
                         "LTLTab.Verification", "LTLTab.fml"])
    (output / "SUCCESS").write_text("Fresh compilation and kernel checking passed.\n")
    print(f"VERIFIED: {len(modules)} source modules; logs at {output}", flush=True)


if __name__ == "__main__":
    main()
