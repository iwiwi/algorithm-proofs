module

public import RangeMode.AgFollowCell

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Digits

def Cursor.y0 (q : Cursor) (a : Band.Params) := q.off/wideAt a q.t
def Cursor.y1 (q : Cursor) (a : Band.Params) := q.off%wideAt a q.t

def summand (a : Band.Params) (X Y : Matrix) (x k : Nat) :=
  let q := location a x
  sample a (left a.H.m) X k (q.lengthAt a.H) q.code (q.y0 a) *
  sample a (right a.H.m) Y k (q.lengthAt a.H) q.code (q.y1 a)

def partialDot (a : Band.Params) (X Y : Matrix) (n : Nat) : Mem :=
  fun x => sumI n (summand a X Y x)

def treeValues (a : Band.Params) (X Y : Matrix) :=
  materialize a.H.m a.H.r a.H.c a.H.z a.H.depth a.H.s X Y

theorem sumI_pad {m n : Nat} (h : m≤n) {f g : VectorI}
    (ha : ∀ j<m, f j=g j) (hb : ∀ j, m≤j → g j=0) : sumI m f=sumI n g := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h,sumI,sumI]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with ht|ht
    · rw [sumI,hb n (Nat.le_of_lt_succ ht),Int.add_zero,ih (Nat.le_of_lt_succ ht)]
    rw [← ht]; exact sumI_congr ha

variable {a : Band.Params} {x : Nat}

theorem address_rc (hx : x<a.H.table) :
    let q := location a x
    q.y0 a<tall a q.t ∧ q.y1 a<wideAt a q.t := by
  have hi := (location_valid hx).off
  have hs : (location a x).s=0 := (begin_valid hx).ended
  rw [hs,full] at hi
  have hw := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr hi,Nat.mod_lt _ hw⟩

theorem dot_shape (hx : x<a.H.table) :
    let q := location a x
    let j := q.lengthAt a.H
    (q.y0 a+1)*(left a.H.m).R^j≤a.Q ∧
    (q.y1 a+1)*(right a.H.m).R^j≤a.Q ∧
    (2^q.t*a.H.z)*2^j=a.d := by
  intro q j
  have he : q.t+j=a.H.depth := Nat.add_sub_of_le (location_valid hx).t
  have hc := address_rc hx
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ hc.1) ?_,
    Nat.le_trans (Nat.mul_le_mul_right _ hc.2) ?_,?_⟩
  · apply Nat.le_of_eq
    apply Eq.trans _ (a.framed.1.trans a.GQ)
    change a.H.r*Rule.rowSize a.H.m^q.t*Rule.rowSize a.H.m^j=_
    rw [Nat.mul_assoc,←Nat.pow_add,he]; rfl
  · apply Nat.le_of_eq
    apply Eq.trans _ (a.framed.2.1.trans a.GQ)
    change a.H.c*Rule.colSize a.H.m^q.t*Rule.colSize a.H.m^j=_
    rw [Nat.mul_assoc,←Nat.pow_add,he]; rfl
  rw [Nat.mul_right_comm,←Nat.pow_add,he]
  exact a.framed.2.2.trans a.dim

theorem address_ok (hx : x<a.H.table) :
    let q := location a x
    q.y0 a<a.Q ∧ q.y1 a<a.Q := by
  have hs := dot_shape hx
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (left _).hr)) hs.1,
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (right _).hr)) hs.2.1⟩

theorem complete_dot (hx : x<a.H.table) (X Y : Matrix) :
    treeValues a X Y x=partialDot a X Y a.d x := by
  have hs := dot_shape hx
  let q := location a x
  let j := q.lengthAt a.H
  let n := 2^q.t*a.H.z
  have he : n*2^j=a.d := hs.2.2
  have hl : n≤a.d := Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (Nat.le_of_eq he)
  rw [treeValues,location_value hx]
  apply sumI_pad hl
  · intro k hk
    have hu : (k+1)*2^j≤a.d := Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.le_of_eq he)
    dsimp only [summand]
    rw [sample_eq hs.1 hu,sample_eq hs.2.1 hu]; rfl
  intro k hk
  have hl' : a.d/(left a.H.m).D^j≤k := by
    change a.d/2^j≤_
    rw [←he,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    exact hk
  unfold summand
  dsimp only
  rw [sample]
  split
  · exact Int.zero_mul _
  exact Int.zero_mul _

end RangeMode.AG
