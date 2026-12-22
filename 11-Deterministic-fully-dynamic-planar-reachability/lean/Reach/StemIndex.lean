module
public import Reach.ScheduleCost

@[expose] public section

/-! Recover the child at the ancestor end of each return by a two-sided comparison and a group test. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

abbrev Entry := Nat × LR.Arm

def over (e : LR.Leaf) (a : Entry) :=
  (LR.start a.2 ≤ LR.stamp e ∧ LR.stamp e ≤ LR.stop a.2) ∧ LR.gate a.2 = LR.ht e

def overIndex : Covers over :=
  ((cover_le (a:=fun a : Entry => LR.start a.2) (b:=LR.stamp)
    (fun q => q.second.second.second.first) (fun q => q.second.first)).flip.both
   (cover_le (a:=LR.stamp) (b:=fun a : Entry => LR.stop a.2)
    (fun q => q.second.first) (fun q => q.second.second.second.second))).both
   (cover_eq (a:=fun a : Entry => LR.gate a.2) (b:=LR.ht)
    (fun q => q.second.second.first) (fun q => q.second.second)).flip

theorem over_ix : Indexable over :=
  ⟨overIndex⟩


def entry (A : State) (p : Call) : Entry := (p.2,armData A p)
def entries (A : State) (E : Wave.Arcs) := (E.filter (isBranch A)).map (entry A)
def stems (A : State) (E : Wave.Arcs) := Range.index overIndex false Prod.fst (entries A E)
def findStem (A : State) (D : Tree Entry) (p : Call) :=
  ((Range.seek overIndex false Prod.fst D (leafData A p)).getD (0,armData A p)).1

namespace View
variable (g : View A E)
include g

theorem over_entry (e : Back A E) (a : Branch A E) :
    over (leafData A e.val) (entry A a.val) ↔ below a e ∧ src a = head e := by
  unfold over entry
  rw [g.interval]
  exact and_congr_right fun _ => ⟨g.distinct (g.from_arm a) (g.returns e).first,
    fun h => congrArg (pre A) h⟩

theorem foundStem (s : stemOf e x) : findStem A (stems A E) e.val = x := by
  let a := tree E s.1
  have h : below a e := .inl s
  have m : entry A a.val ∈ entries A E := List.mem_map.mpr ⟨a.val,g.branch_iff.mpr a.property,rfl⟩
  obtain ⟨z,q,⟨t,u⟩,_⟩ :=
    (Range.selected overIndex false Prod.fst (entries A E) (leafData A e.val)).witness
      ⟨m,(g.over_entry e a).mpr ⟨h,rfl⟩⟩
  obtain ⟨p,v,rfl⟩ := List.mem_map.mp t
  let b : Branch A E := ⟨p,g.branch_iff.mp v⟩
  obtain ⟨l,r⟩ := (g.over_entry e b).mp u
  change ((Range.select overIndex false Prod.fst (entries A E) (leafData A e.val)).getD _).1 = _
  rw [q]
  exact congrArg dst (g.same (a:=b) (b:=a) l h r)

end View

end

end Reach.DF
