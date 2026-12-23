#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build
lake build Challenge
lake env lean Audit.lean
lake env leanchecker --fresh Solution
lake env leanchecker Diameter Solution
lake env lean -R .. ../verification/inventory.lean
