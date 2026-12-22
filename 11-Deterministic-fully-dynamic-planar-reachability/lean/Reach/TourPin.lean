module
public import Reach.NextRank

@[expose] public section

/-! The dart carrier for reconstruction consists of ordered endpoint pairs. Treat an inverse tree tour as a sequence of splits, one per tree edge. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

abbrev Pin (A : State) (E : Wave.Arcs) (r : Nat) :=
  {z : Call // localG A E r z.1 z.2}

namespace Pin

instance : Listed (Pin A E r) := finite_support (L:=E) (fun _ h => h.2.2.1)

def fromV (i : Pin A E r) := i.val.1
def along (i : Pin A E r) := i.val.2
def num (k : Rank) (i : Pin A E r) := k i.fromV i.along

variable {k : Rank} (t : Tour A E r k) {i j : Pin A E r}

def mate (t : Tour A E r k) (i : Pin A E r) : Pin A E r :=
  ⟨(i.along,i.fromV),t.g.symmetric.on _ i.property⟩

theorem inv (t : Tour A E r k) (i : Pin A E r) : mate t (mate t i) = i := rfl

theorem diff (t : Tour A E r k) (i : Pin A E r) : mate t i ≠ i :=
  fun h => i.property.2.2.2 (congrArg along h)

def active (i : Pin A E r) := forestG A i.fromV i.along

open Classical in
noncomputable def pull (t : Tour A E r k) (i : Pin A E r) : Pin A E r :=
  if i.active then mate t i else i

theorem on (t : Tour A E r k) (h : i.active) : pull t i = mate t i := ite_eq_left h
theorem off (t : Tour A E r k) (h : ¬i.active) : pull t i = i := ite_eq_right h

theorem twin (t : Tour A E r k) (i : Pin A E r) : pull t (pull t i) = i := by
  by_cases p : i.active
  · rw [on t p,on t (show (mate t i).active from (forest_both A) p),inv]
  rw [off t p,off t p]

theorem active_iff (t : Tour A E r k) : pull t i ≠ i ↔ i.active :=
  ⟨fun h => Classical.byContradiction (fun u => h (off t u)),fun v => by
    rw [on t v]; exact diff t i⟩

theorem unique (p : i.fromV = j.fromV) (q : i.along = j.along) : i=j :=
  Subtype.ext (Prod.ext p q)

theorem inject (t : Tour A E r k) : Inject (num k : Pin A E r → Nat) :=
  fun {i j} h => unique (t.exactAt i.property j.property h).1 (t.exactAt i.property j.property h).2

theorem child_lt (t : Tour A E r k) (h : child A i.fromV i.along) :
    num k i < num k (mate t i) :=
  ((t.segment h i.property.1 (mate t i).property).mp (t.g.refl h.1)).1

theorem cut_down (t : Tour A E r k) (h : child A i.fromV i.along) (j : Pin A E r) :
    Chords.band (num k) i (mate t i) j ↔ anc A i.along j.fromV := by
  have v := child_lt t h
  have d := t.segment h i.property.1 j.property
  change anc A i.along j.fromV ↔ num k i < num k j ∧ num k j ≤ num k (mate t i) at d
  rw [d]; unfold Chords.band; omega

def plainRig {π : Pin A E r → Pin A E r} (h : Inject π) : Rig (Pin A E r) :=
  ⟨π,id,h,fun _ => rfl⟩

noncomputable def splitRig (t : Tour A E r k) {π : Pin A E r → Pin A E r} (h : Inject π) :
    Rig (Pin A E r) := ⟨π,pull t,h,twin t⟩

theorem extends_r (t : Tour A E r k) {π : Pin A E r → Pin A E r} (h : Inject π) :
    Chords.Ext (plainRig h) (splitRig t h) :=
  ⟨rfl,fun v => False.elim (v rfl)⟩

end Pin

end Reach.DF
