#!/usr/bin/env bash
# No Python packages are needed.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -B -E -S reference.py
python3 -B -E -S certificate.py
python3 -B -E -S passes.py
python3 -B -E -S precision.py
python3 -B -E -S blocks.py
python3 -B -E -S digits.py
python3 -B -E -S ultra.py
