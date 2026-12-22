module

public import RangeMode.AgRowsIter
public import RangeMode.AgCheckMode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sweep (Pool)
open Thin

def recordWidth (a : Band.Params) := slots a+a.G
def recordCount (a : Band.Params) := a.w*recordWidth a

theorem width_G (a : Band.Params) : recordWidth a≤2*a.G := by
  unfold recordWidth; have := slotG a; omega

theorem w_Z (a : Band.Params) : a.w≤a.Z := Nat.le_trans a.wt a.tiny

theorem G_N (a : Band.Params) : a.G≤a.N := Nat.le_trans a.g_le a.QN

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Pool} {j x y k n : I → Nat}

theorem PoolShape.size_eq (h : PoolShape e a p) (i : I) : recordSize (p i)=recordWidth (a i) := by
  rw [recordSize,h.capEq,h.widthG]; rfl

theorem PoolShape.recordBound (h : PoolShape e a p) :
    Word e (fun i => recordSize (p i)) := by
  apply h.broad; intro i; rw [h.size_eq]
  have := width_G (a i); have := G_N (a i); omega

theorem PoolShape.length (h : PoolShape e a p) : Know e (fun i => recordSize (p i)) :=
  h.lastSlot.add h.columns h.recordBound

structure Picks (e : Env I) (a : I → Band.Params) (p : I → Pool) (n : I → Nat) : Prop
    extends PoolShape e a p where
  history : KnownRows e n (fun i => recordSize (p i)) (fun i => pickRecord (p i))

theorem Picks.pull (h : Picks e a p n) (hf : Refines e g f) :
    Picks g (fun i => a (f i)) (fun i => p (f i)) (fun i => n (f i)) :=
  ⟨h.toPoolShape.pull hf,h.history.pull hf⟩

theorem Picks.refKey (h : Picks e a p n) (hj : Know e j) (hj' : ∀ i, j i<n i)
    (hx : Know e x) (hi : ∀ i, x i≤(p i).P) :
    Know e (fun i => (p i).ref (j i) (x i)) := by
  have hl i : x i<recordSize (p i) := by unfold recordSize; have := hi i; omega
  apply (h.history.cell (Refines.refl e) hj hj' hx hl).pos.congr
  intro i; simp [pickRecord,Thin.append,Nat.lt_succ_of_le (hi i),greedyTape]

theorem Picks.slot (h : Picks e a p n) (hj : Know e j) (hj' : ∀ i, j i<n i)
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) :
    Know e (fun i => (p i).picked (x i) (j i)) := by
  have hl i : (p i).P+1+x i<recordSize (p i) := Nat.add_lt_add_left (hi i) _
  have ht := h.lastSlot.add hx (h.recordBound.le (fun i => Nat.le_of_lt (hl i)))
  apply (h.history.cell (Refines.refl e) hj hj' ht hl).pos.congr
  intro i; simp [pickRecord,Thin.append,pickTape,Nat.not_lt_of_ge (Nat.le_add_right ((p i).P+1) (x i))]

theorem Picks.selected (h : Picks e a p n) (hj : Know e j) (hj' : ∀ i, j i<n i)
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) :
    Know e (fun i => (p i).ref (j i) ((p i).picked (x i) (j i))) :=
  h.refKey hj hj' (h.slot hj hj' hx hi) (fun _ => Pool.slot_lt ..)

end RangeMode.AG
