#!/usr/bin/env bash
# Run inside an Ubuntu terminal. Keep the window open after completion/error.
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd -- "$script_dir" || exit 1
output_dir=${1:-"$script_dir/benchmark_results/sequential-5s-$(date +%Y%m%d-%H%M%S)"}
python3 -u run_benchmarks_sequential.py --output "$output_dir" --timeout 5 --memory-mb 1024
benchmark_exit=$?
printf '\n任务退出码：%s\n结果目录：%s\n' "$benchmark_exit" "$output_dir"
read -r -p '按回车关闭此终端窗口……' _
exit "$benchmark_exit"
