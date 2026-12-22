#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
case "$*" in ''|--quick|--full) ;; *) echo "usage: bash verification/test.sh [--quick|--full]" >&2; exit 2;; esac
export LEAN_NUM_THREADS=1
python3 -B -c 'import networkx as nx; print("NetworkX", nx.__version__)'
bash lean/scripts/build_indexed.sh
if [[ $* == --quick ]]; then
  python3 -B verification/test_poll.py --quick
  exit
fi
python3 -B verification/test_poll.py
python3 -B verification/test_threshold.py
if [[ $* == --full ]]; then
  python3 -B verification/test_poll.py --gray4 | tee lean/results/gray4.txt
  python3 -B verification/verify_gray.py lean/results/gray4.txt
fi
