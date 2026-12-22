"""Review the local definitions used by the fixed instruction dispatcher.

This is a supplementary source check. No proof depends on its output.
Run after the Lean build.
"""
from pathlib import Path
from subprocess import run
import re

root = Path(__file__).resolve().parents[1]/"lean"
audit = run(["lake", "env", "lean", "--trust=0", "-j2", "-M4096", "-DwarningAsError=true",
             "../verify/ModelAudit.lean"], stdout=-1, text=True, cwd=root, check=True)
graph = {}
for line in audit.stdout.splitlines():
    f, *deps = line.split()
    assert f.startswith(("Interval.", "_private.Interval.")), f
    assert f not in graph
    graph[f] = set(deps)

allowed = set("""
And Bool Bool.casesOn Bool.false Bool.not Bool.true Decidable Decidable.decide
Decidable.isFalse Decidable.isTrue Eq Eq.ndrec Eq.refl Eq.symm GT.gt GetElem?.getElem?
HAdd.hAdd HAppend.hAppend HDiv.hDiv HEq HEq.refl HMul.hMul HPow.hPow HSub.hSub
LE.le LE.mk LT LT.lt LT.mk List List.casesOn List.cons List.head? List.instAppend
List.instGetElem?NatLtLength List.length List.nil List.tail Max.max Nat Nat.casesOn
Nat.decLe Nat.decLt Nat.instDiv Nat.instMax Nat.succ Ne Not OfNat.ofNat Option
Option.casesOn Option.filter Option.getD Option.isSome Option.map Option.none
Option.some Or PProd PProd.mk PUnit PUnit.unit Prod Prod.casesOn Prod.fst Prod.mk
Prod.snd Unit Unit.unit dite eq_of_heq id inferInstance instAddNat instDecidableAnd
instDecidableEqBool instDecidableEqNat instDecidableNot instDecidableOr instHAdd
instHAppendOfAppend instHDiv instHMul instHPow instHSub instLENat instLTNat
instMulNat instNatPowNat instOfNatNat instPowNat instSubNat ite optParam
""".split())
external = {d for ds in graph.values() for d in ds
            if not d.startswith(("Interval.", "_private.Interval."))}
# Lean 4.35 generates sparse matches. Only their matchers and constructor
# eliminators may use these extra core symbols (a constant tag mask).
sparse = set("""Nat.ne_of_beq_eq_false Nat.shiftRight Option.ctorIdx Option.rec
Nat.hasNotBit List.ctorIdx Nat.land List.rec""".split())
assert external <= allowed | sparse, external - allowed - sparse
for f, ds in graph.items():
    if ds & sparse:
        assert re.search(r"\.(?:match|_sparseCasesOn)_\d+$", f), f

def calls(name):
    return {f for f, ds in graph.items() if name in ds}

def family(prefix, suffixes):
    return {prefix + s for s in suffixes.split()}

base = "Interval.Live."
engine = base + "Engine."
op = {f for f in graph if re.fullmatch(re.escape(engine)+r"op_\w+", f)}
ret = {f for f in graph if re.fullmatch(re.escape(engine)+r"k_\w+", f)}
assert len(op) == 73 and len(ret) == 131
assert calls("HAppend.hAppend") == {base+"Phys.push"}
assert "h ++ [⟨head,p⟩]" in (root/"Interval/Model.lean").read_text()
assert calls("GetElem?.getElem?") == family(base, "RAM.load Phys.cargo Phys.peek Phys.peekD Phys.peekF")
assert calls("HPow.hPow") == family(engine, "op_lookup op_assign parameters Handbook.dispatch")
assert calls("HDiv.hDiv") == family(engine, "op_sort op_select op_plan op_width Handbook.dispatch")

cache = family(base+"Eval.", "planCells vertices nodes")
recurs = {f for f, ds in graph.items() for d in ds if d.endswith(".brecOn")}
assert recurs == cache, recurs
# The three generated helpers implement the structural recursors above.
helpers = {base + "Plan.brecOn.go", "Interval.OrderedKeys.Slots.brecOn.go",
           "Interval.OrderedKeys.Tree.brecOn.go"}
for f, ds in graph.items():
    if any(d.endswith(".rec") for d in ds):
        assert (f in helpers or f.endswith((".casesOn", ".brecOn", ".below"))
                or re.search(r"\._sparseCasesOn_\d+$", f)), f
    for d in ds:
        assert not d.startswith(("WellFounded.", "Classical.")), (f,d)
# Detect direct or mutual calls through all the local definitions.
seen = set()
def walk(f, path):
    assert f not in path, (f,path)
    if f in seen:
        return
    for d in graph[f]:
        if d in graph:
            walk(d, path | {f})
    seen.add(f)
for f in graph:
    walk(f, set())
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
print(f"local definitions={len(graph)} requests={len(op)} continuations={len(ret)}")
print("recursive metadata", *sorted(recurs))
print("indexed array readers", *sorted(calls("GetElem?.getElem?")))
print("single-cell array append", *sorted(calls("HAppend.hAppend")))
print("power-of-two shifts", *sorted(calls("HPow.hPow")))
print("halving", *sorted(calls("HDiv.hDiv")))
print("external symbol list and recursion check passed")
