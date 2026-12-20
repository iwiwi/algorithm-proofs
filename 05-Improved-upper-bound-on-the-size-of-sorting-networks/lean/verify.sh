#!/usr/bin/env bash
# Local proof checks. Start from a clean directory with Lean 4.37.0 available.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in
  ''|--fresh) ;;
  *) echo 'usage: bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
if ! lake build Lift > "$out/build" 2>&1; then
  tail -n 80 "$out/build" >&2
  exit 1
fi
tail -n 1 "$out/build"
lake env lean Audit.lean | tee "$out/axioms"
python3 -I -S - "$out/axioms" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text(encoding="utf-8")
found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", s)
wanted = {
    "VariableTree.Analysis.all_widths_of_grid",
    "VariableTree.Analysis.Strip.tables_of_grid",
    "VariableTree.Analysis.SmallRatio.eight_terms",
    "VariableTree.Analysis.SmallRatio.rounded_bound",
    "VariableTree.Analysis.SmallRatio.zero_bound",
    "VariableTree.Analysis.SmallRatio.ray",
    "VariableTree.Analysis.SmallRatio.lower_ratio",
    "VariableTree.Analysis.all_widths",
    "VariableTree.Analysis.upper_of_tables",
    "VariableTree.Analysis.prices_of_tables",
    "VariableTree.Analysis.test_budget",
    "VariableTree.Analysis.tilt_debit",
    "VariableTree.Analysis.contract",
    "VariableTree.Ordered.all_widths",
    "VariableTree.Ordered.zero_one",
    "VariableTree.Profiles.Sampling.upper_of_scalar",
    "VariableTree.Profiles.Sampling.scalar_majorant",
    "VariableTree.Profiles.simultaneous",
    "VariableTree.compressor",
    "VariableTree.upper_of_tree",
    "VariableTree.History.growth",
    "PolarSweep.hasPrescribedFamilyContractor",
    "ReserveLiftTransfer.exists_conditional_transfer_sort",
    "VariableTree.Analysis.all_widths_of_certificate",
    "VariableTree.Analysis.Sweep.Certificate.decisions",
    "VariableTree.Analysis.Sweep.Cover.point",
    "VariableTree.Analysis.Sweep.Exclude.impossible",
    "VariableTree.Analysis.Sweep.Test.comparison",
    "VariableTree.Analysis.Sweep.entropy_inverse",
    "VariableTree.Analysis.all_widths_of_decisions",
    "VariableTree.Analysis.StepCost.Decisions.grid",
    "VariableTree.Analysis.StepCost.Trial.exchange",
    "VariableTree.Analysis.StepCost.quote",
    "VariableTree.Analysis.StepCost.Rays.read",
    "VariableTree.Analysis.StepCost.fraction_identity",
    "VariableTree.Analysis.StepCost.Parent.fee",
    "VariableTree.Analysis.StepCost.cost_lower",
    "VariableTree.Analysis.StepCost.support8",
    "VariableTree.Analysis.StepCost.inward",
    "VariableTree.Analysis.StepCost.decomposition",
    "VariableTree.Analysis.all_widths_of_boxes",
    "VariableTree.Analysis.Boxes.Checks.coverage",
    "VariableTree.Analysis.Boxes.Tree.read",
    "VariableTree.Analysis.Boxes.Ticket.paid",
    "VariableTree.Analysis.Boxes.Port.read",
    "VariableTree.Analysis.Boxes.Fee.read",
    "VariableTree.Analysis.Boxes.small",
    "VariableTree.Analysis.Boxes.Mix.read",
    "VariableTree.Analysis.Boxes.Key.facing",
    "VariableTree.Analysis.Boxes.ChildSpan.read",
    "VariableTree.Analysis.Boxes.ParentCheck.read",
    "VariableTree.Analysis.Boxes.CheckLine.read",
    "VariableTree.Analysis.Boxes.Axis.selected",
    "VariableTree.Analysis.Boxes.Discount.read",
    "VariableTree.Analysis.Boxes.Weight.read",
    "VariableTree.Analysis.Boxes.Maximum.read",
    "VariableTree.Analysis.Boxes.Span.bounds",
    "VariableTree.Analysis.Boxes.Meter.read",
    "VariableTree.Analysis.Boxes.Gain.read",
    "VariableTree.Analysis.Boxes.Frame.ratio",
    "VariableTree.Analysis.Boxes.Frame.chart",
    "VariableTree.Analysis.Scales.lower",
    "VariableTree.Analysis.Scales.upper",
    "VariableTree.Analysis.Scales.two_ends",
    "VariableTree.Analysis.Scales.bar_mono",
    "VariableTree.Analysis.Scales.exist",
    "VariableTree.Analysis.Scales.realize",
    "VariableTree.Analysis.Series.mesh",
    "VariableTree.Analysis.Series.log42",
    "VariableTree.Analysis.Series.log55",
    "VariableTree.Analysis.Series.small42",
    "VariableTree.Analysis.Series.small55",
    "VariableTree.Analysis.Series.exp42",
    "VariableTree.Analysis.Series.exp55",
    "VariableTree.Analysis.Fixed.direct42",
    "VariableTree.Analysis.Fixed.horner55",
    "VariableTree.Analysis.Fixed.exponential42",
    "VariableTree.Analysis.Fixed.exponential55",
    "VariableTree.Analysis.Fixed.complement42",
    "VariableTree.Analysis.Fixed.complement55",
    "VariableTree.Analysis.Fixed.exp_at_zero",
    "VariableTree.Analysis.Fixed.base42",
    "VariableTree.Analysis.Fixed.base55",
    "VariableTree.Analysis.Fixed.shifted",
    "VariableTree.Analysis.Fixed.shift",
    "VariableTree.Analysis.Fixed.tiny",
    "VariableTree.Analysis.Fixed.frac42",
    "VariableTree.Analysis.Fixed.frac55",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(found) != len(wanted) or {name for name,_ in found} != wanted:
    sys.exit("incomplete axiom report")
for name, terms in found:
    if not {t.strip() for t in terms.split(",")} <= allowed:
        sys.exit("unexpected axiom in " + name)
print("PASS for the conditional implications and the series bound")
PY
if [[ $* == --fresh ]]; then
  lake env leanchecker --fresh Lift
  echo "PASS for fresh kernel replay"
fi
