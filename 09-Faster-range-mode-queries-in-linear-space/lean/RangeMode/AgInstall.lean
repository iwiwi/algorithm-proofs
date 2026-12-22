module

public import RangeMode.AgOnline

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- The scalar fields precede the magnitude/sign array. -/
def fields (A : List Nat) (a : Band.Params) : Tape := fun j =>
  if j=0 then a.q else if j=1 then a.b else if j=2 then a.r else
    if j=3 then a.v else (Fine.data a.board A).size

def writeFields (A : List Nat) (a : Band.Params) (m : Tape) : Tape :=
  paint m (Concrete.cap A.length) 5 (fields A a)

def install (A : List Nat) (a : Band.Params) (m : Tape) : Tape :=
  let d := Fine.data a.board A
  paint (writeFields A a m) (imageBase A.length) (2*d.size) (image d)

variable {A : List Nat} {a : Band.Params} {m : Tape} {c : Bulk.Core}

theorem installed (h : Fine.Linked c A.length a) (hb : Fine.Book A a.B a.Q m) :
    StoredIndex A a (install A a m) := by
  have hl : EqTo (imageBase A.length) (install A a m) (writeFields A a m) :=
    paint_prefix (Nat.le_refl _)
  have hh : EqTo (Concrete.cap A.length) (install A a m) m :=
    (hl.weaken (Nat.le_add_right ..)).trans (paint_prefix (Nat.le_refl _))
  have hk : Machine.Keep (12*A.length) m (install A a m) :=
    hh.weaken (Nat.mul_le_mul_right _ (by decide : 12≤128))
  have he (j : Nat) (hj : j<5) :
      install A a m (Concrete.cap A.length+j)=fields A a j :=
    (hl _ (Nat.add_lt_add_left hj _)).trans (paint_take hj)
  exact ⟨Fine.retain h.clock.toShape hb hk,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),he 3 (by decide),he 4 (by decide),fun _ hj => paint_take hj⟩

theorem small_paint {w : Nat} {n d : Nat} {v : Tape} (hm : Small w m)
    (hv : Small w v) : Small w (paint m d n v) := by
  intro i
  unfold paint
  split
  · exact hv _
  exact hm _

theorem fields_small (h : Fine.Linked c A.length a) :
    Small (Concrete.width A.length) (fields A a) := by
  have hx := fitsImage h
  have hk := kept_fits h
  have hw : a.L<2^Concrete.width A.length := by
    rw [word h]; exact Nat.lt_trans Nat.lt_two_pow_self (within (by omega))
  have ho := a.ord
  unfold Band.Params.L at hw
  intro i
  unfold fields
  repeat' first | split | omega

theorem install_small (h : Fine.Linked c A.length a)
    (hx : ∀ x ∈ A, x < 2^Concrete.width A.length) (hm : Small (Concrete.width A.length) m) :
    Small (Concrete.width A.length) (install A a m) :=
  small_paint (small_paint hm (fields_small h)) (layout h hx).2.2.1

end RangeMode.AG
