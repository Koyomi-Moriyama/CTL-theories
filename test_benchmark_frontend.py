#!/usr/bin/env python3
"""Test the unverified text frontend independently of the tableau proof."""
import argparse
import json
import random
import re
import subprocess


def invoke(executable, formula, option=None):
    return subprocess.run([executable]+([option] if option else []), input=formula,
                          text=True, capture_output=True, timeout=5)


def read_nnf(text):
    tokens = iter(re.findall(r'\(|\)|"(?:[^"\\]|\\.)*"|[a-z]+', text))
    def read():
        assert next(tokens) == '('
        op = next(tokens)
        if op in ('var','neg'):
            result=(op,json.loads(next(tokens)))
        elif op in ('enext','anext'):
            result=(op,read())
        else:
            result=(op,read(),read())
        assert next(tokens) == ')'
        return result
    result=read()
    assert next(tokens,None) is None
    return result


def evaluate(formula, edges, valuation):
    worlds=set(range(len(edges)))
    def pre(states, universal):
        return {i for i,e in enumerate(edges) if (e <= states if universal else bool(e & states))}
    def until(a,b,universal):
        current=set(b)
        while True:
            new=b | (a & pre(current,universal))
            if new==current:return new
            current=new
    def globally(a,universal):
        current=set(worlds)
        while True:
            new=a & pre(current,universal)
            if new==current:return new
            current=new
    def run(f):
        op=f[0]
        if op=='var':return valuation[f[1]]
        if op=='neg':return worlds-valuation[f[1]]
        if op=='true':return worlds
        if op=='false':return set()
        a=run(f[1])
        if op=='not':return worlds-a
        if op in ('AX','anext'):return pre(a,True)
        if op in ('EX','enext'):return pre(a,False)
        if op in ('AG','EG'):return globally(a,op=='AG')
        if op in ('AF','EF'):return until(worlds,a,op=='AF')
        b=run(f[2])
        if op=='and':return a & b
        if op=='or':return a | b
        if op=='implies':return (worlds-a) | b
        if op in ('AU','aunt'):return until(a,b,True)
        if op in ('EU','eunt'):return until(a,b,False)
        if op in ('AB','abef'):return worlds-until(worlds-a,b,False)
        if op in ('EB','ebef'):return worlds-until(worlds-a,b,True)
        raise ValueError(op)
    return run(formula)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable')
    args=parser.parse_args()
    semantic=[('True','SAT'),('False','UNSAT'),('p & ~p','UNSAT'),('p | ~p','SAT'),
        ('EX p & EX ~p','SAT'),('AX p & EX ~p','UNSAT'),('AX False','UNSAT'),
        ('AF p & AG ~p','UNSAT'),('EF p & AG ~p','UNSAT'),('EG p & AF ~p','UNSAT'),
        ('A(p U p)','SAT'),('E(p U p)','SAT'),('A(p B p) & p','UNSAT'),
        ('E(p B p) & p','UNSAT'),('EX E(p U p)','SAT'),('~(AG p => AF p)','UNSAT'),
        ('p & (p => False)','UNSAT')]
    for text,expected in semantic:
        result=invoke(args.executable,text)
        assert result.returncode==0 and result.stdout.strip()==expected,(text,result.stdout,result.stderr)
    malformed=['','A(p)','A(p U)','p garbage','p &','EX','A(p R q)','@p','p => => q']
    for text in malformed:
        result=invoke(args.executable,text)
        assert result.returncode==2,(text,result.stdout)
    p,q,r=('var','p'),('var','q'),('var','r')
    examples=[('p | q & r',('or',p,('and',q,r))),
        ('p => q => r',('implies',p,('implies',q,r))),
        ('AX p & q',('and',('AX',p),q)),
        ('A(p | q U r & p)',('AU',('or',p,q),('and',r,p))),
        ('~E(p U q)',('not',('EU',p,q))),
        ('~A(p U q)',('not',('AU',p,q))),
        ('A(p B q)',('AB',p,q)),('E(p B q)',('EB',p,q)),
        ('~A(p B q)',('not',('AB',p,q))),
        ('~E(p B q)',('not',('EB',p,q))),
        ('True',('true',)),('False',('false',))]
    examples += [(op+' (p | ~q)',(op,('or',p,('not',q)))) for op in ['AX','EX','AF','EF','AG','EG']]
    examples += [('AG EF p',('AG',('EF',p))),('~AG AF p',('not',('AG',('AF',p))))]
    normalized=[]
    for text,expected in examples:
        result=invoke(args.executable,text,'--nnf')
        assert result.returncode==0,(text,result.stderr)
        normalized.append((text,expected,read_nnf(result.stdout)))
    rng=random.Random(20261216)
    for _ in range(250):
        size=rng.randrange(1,6)
        edges=[{j for j in range(size) if rng.random()<0.4} for _ in range(size)]
        for edge in edges:
            if not edge:edge.add(rng.randrange(size))
        valuation={atom:{i for i in range(size) if rng.random()<0.5} for atom in ['', 'p','q','r']}
        for text,expected,actual in normalized:
            assert evaluate(expected,edges,valuation)==evaluate(actual,edges,valuation),(text,edges,valuation)
    print(json.dumps(dict(solver_examples=len(semantic),malformed_rejected=len(malformed),
        syntax_examples=len(examples),finite_models=250,normalization_comparisons=250*len(examples)),indent=2))


if __name__=='__main__':
    main()
