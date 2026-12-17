#!/usr/bin/env bash
# Use the toolchain and manifest included in this directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake build
lake env lean -DautoImplicit=false Audit.lean
