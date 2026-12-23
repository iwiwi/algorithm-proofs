module

public import Convolution.Flow.Reports

@[expose] public section
set_option autoImplicit false

/-! Construct just the restricted offer index and the common suffix
list. Every prefix uses a pointer to each of these objects. -/

namespace MSSC
namespace Probe

def indexCost (j : Probe) (D : Mask) :=
  2^D.length + rightMass D + (2^j.d + (parts j.d j.k).length) + (j.thin D).length

theorem index_le (j : Probe) (D : Mask) : j.indexCost D ≤ j.debitBill D := by
  rw [indexCost,debitBill,setup,size_eq]
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) D.length
  have := right_le D
  have h := j.thin_le D
  omega

theorem left_le (j : Probe) (D : Mask) : 2^D.length + 3^D.length ≤ j.debitBill D := by
  rw [debitBill,setup]
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) D.length
  have h : 0 ≤ 2^j.d := Nat.zero_le _
  omega

theorem index_space (j : Probe) {D : Mask} {t : SplitPlan}
    (hd : D.length = t.m) (hb : j.j = t.B) (hs : j.d = t.d) (hy : j.k-j.l = t.y) :
    j.indexCost D ≤ 5*t.room := by
  have hr := Nat.le_trans (right_le D) (show 3^D.length ≤ t.room by rw [hd]; exact t.prefixRoom)
  have ht := thin_bound hd hb hs hy
  have hl := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t.m) t.prefixRoom
  have hu := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t.d) t.partsRoom
  have hv := Nat.le_trans (parts_le t.d j.k) t.partsRoom
  unfold indexCost
  rw [hd,hs]
  omega

def directory (j : Probe) (D : Mask) := (j.bucket D,chosen j.d j.k j.l)

end Probe

namespace Ready
variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Probe}
  {D : I → Mask}

def directory (h : Ready n x p) (hd : Known n x D) :
    Work n x (fun i => (p i).directory (D i)) (fun i => (p i).indexCost (D i)) := by
  let b i := (p i).indexCost (D i)
  let r i := (p i).thin (D i)
  have h₁ := hd.allRight.filter (f := fun i => broad (p i).j)
    ((h.j.known.member _).broad ((ShortRows.allRight hd.small).arg x))
  have h₂ : Batch n x r b := by
    apply (h₁.grow (.by_le fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).cross
      ((layer_work h.d (h.k.sub h.l).known).grow (.by_le fun _ => Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))))
    apply Within.by_le
    intro i
    unfold Probe.thin
    rw [length_cross]
    exact Nat.le_add_left _ _
  have hs : ShortRows n r :=
    ((ShortRows.allRight hd.small).filter (fun i => broad (p i).j)).cross (ShortRows.layer h.d.poly _)
  have hg := (h.member r).offer (hd.member r) (hs.arg x)
  have hv := h₂.map (f := fun i y => ((p i).offer (D i) y,y))
    (hg.fast.pair (Fast.id _).snd)
  have hk : ShortRows n (fun i => (r i).map fun y => ((p i).offer (D i) y,y)) :=
    .image (hg.small.pair hs)
  have hy := (parts_work h.d h.k.known).filter
    (f := fun i u => decide (pop u.1 = (p i).l))
    (((ShortRows.parts h.d.poly _).arg x).fst.pop.eq (h.l.known.member _))
  exact (hv.group (Small.fst hk)).both (hy.code.weaken fun _ =>
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

end Ready
end MSSC
