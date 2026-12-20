#!/usr/bin/env python3
"""Optional wide audit after building Solution and Shellsort.Demo with Lean 4.37.0."""
import re
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROGRAM = r"""
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut theorems := 0
  let mut seen : NameSet := {}
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless [`Shellsort, `Solution, `Intervals, `Hints].contains m.getRoot do continue
    seen := seen.insert m
    total := total + 1
    if ci.isTheorem then
      theorems := theorems + 1
    let axs ← collectAxioms name
    let extras := axs.filter fun a =>
      ![`propext, `Quot.sound, `Classical.choice].contains a
    unless extras.isEmpty do
      throwError "unexpected axiom dependencies of {name} in {m}, {extras}"
  unless seen.toList.length == __MODULE_COUNT__ do
    throwError "incomplete import set"
  IO.println s!"Checked axiom lists for {total} declarations ({theorems} theorem entries) in {seen.toList.length} modules."
"""


def main():
    modules = ['Solution', 'Hints', 'Intervals']
    for src in sorted((ROOT / 'Shellsort').rglob('*.lean')):
        name = '.'.join(src.relative_to(ROOT).with_suffix('').parts)
        if not re.fullmatch(r'Shellsort(?:\.[A-Za-z_][A-Za-z0-9_]*)+', name):
            raise ValueError(name)
        modules.append(name)
    if not (ROOT / '.lake/build/lib/lean/Solution.olean').exists():
        raise SystemExit('Build Solution and Shellsort.Demo first.')
    code = 'module\n\nimport Lean\n'
    code += ''.join(f'import all {m}\n' for m in sorted(modules))
    code += PROGRAM.replace('__MODULE_COUNT__', str(len(modules)))
    with TemporaryDirectory(dir=ROOT / '.lake') as folder:
        audit = Path(folder) / 'Closure.lean'
        audit.write_text(code, encoding='utf-8')
        run(['lake', 'env', 'lean', '--trust=0', audit], check=True, cwd=ROOT)


if __name__ == '__main__':
    main()
