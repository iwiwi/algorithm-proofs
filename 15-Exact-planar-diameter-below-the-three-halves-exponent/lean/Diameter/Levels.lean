module

public import Diameter.Progress

@[expose] public section

/-!
# An integer depth bound

There are 24 slots within every dyadic range. A proper split drops
at least one slot or changes permanently to the second criterion.
-/

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece

variable {X Y : Type} {G : Layout X Y} {k r L x y : Nat} {u v w : Patch G}

def slot (x : Nat) := 24*x.log2 + 24*x / 2^x.log2

theorem upper (x : Nat) : slot x < 24*x.log2+48 := by
  have q : x < 2^(x.log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at q
  have t : 24*x / 2^x.log2 < 48 := (Nat.div_lt_iff_lt_mul
    (Nat.two_pow_pos _)).mpr (by omega)
  unfold slot; omega

theorem lower (p : 0 < x) : 24*x.log2+24 ≤ slot x := by
  have t := Nat.mul_le_mul_left 24 (Nat.log2_self_le (Nat.ne_of_gt p))
  exact Nat.add_le_add_left ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr t) _

theorem drop (p : 0 < x) (bound : 24*y ≤ 23*x) : slot y < slot x := by
  have b := logmono (show y ≤ x by omega)
  by_cases eq : y.log2 = x.log2
  · have t := Nat.log2_self_le (Nat.ne_of_gt p)
    have a := Nat.div_mul_le_self (24*y) (2^x.log2)
    have d : 24*y / 2^x.log2 + 1 ≤ 24*x / 2^x.log2 := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.succ_mul]
      omega
    unfold slot
    rw [eq]
    omega
  have := upper y
  have := lower p
  omega

def block (k : Nat) := 24*k+48
def height (k : Nat) := block k+block k

theorem in_block (room : 7*u.p.h+2 < 2^k) : slot u.p.h < block k ∧ slot u.p.marks < block k := by
  have pos : 0 < k := by cases k <;> simp at * <;> omega
  have := bound_rounds (h:=u.p.h) (k:=k) (by omega) pos
  unfold Planar.QFace.rounds at this
  have := logmono u.p.mark_bound
  have := upper u.p.h
  have := upper u.p.marks
  unfold block; omega

noncomputable def level (r k : Nat) (u : Patch G) :=
  if r < u.p.h then block k+slot u.p.h else slot u.p.marks

theorem initial (room : 7*u.p.h+2 < 2^k) : level r k u < height k := by
  obtain ⟨_,_⟩ := in_block room
  unfold level height; split <;> omega

theorem drop_size (room : 7*u.p.h+2 < 2^k) (large : r < u.p.h)
    (p : 24*v.p.h ≤ 23*u.p.h) : level r k v < level r k u := by
  have lt := drop (positive u) p
  rw [level,level,ite_eq_left large]
  have := (in_block (u:=v) (k:=k) (by omega)).2
  split <;> omega

theorem drop_marks (small : u.p.h ≤ r) (le : v.p.h ≤ u.p.h)
    (p : L*Layout.side r < u.p.marks) (q : 24*v.p.marks ≤ 23*u.p.marks) :
    level r k v < level r k u := by
  rw [level,level,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact drop (by omega) q

theorem Turn.fall (t : Turn r L u (some (v,w))) (room : 7*u.p.h+2 < 2^k) :
    Common u v w ∧ level r k v < level r k u ∧ level r k w < level r k u := by
  cases t with
  | size a h l m => exact ⟨a,drop_size room h l,drop_size room h m⟩
  | ports a h p l m => exact ⟨a,drop_marks h a.left p l,drop_marks h a.right p m⟩

end Diameter.Carve
