module

public import RangeMode.DenseFields

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

def classes (a : Ref.Core) := a.b.Z*4*a.b.R*a.b.R
def code (a : Ref.Core) (u z l r : Nat) := pair a.b.R (pair a.b.R (pair 4 u z) l) r
def col (a : Ref.Core) (c : Nat) := c/a.b.R/a.b.R/4

theorem cp (a : Ref.Core) : 0 < classes a :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.b.zp (by decide)) a.b.hr) a.b.hr
theorem gp (a : Ref.Core) : 0 < a.b.groups :=
  Nat.pos_of_mul_pos_right (show 0 < a.b.groups*a.b.E by rw [a.b.split]; exact a.dp)

theorem col_lt {a : Ref.Core} {c : Nat} (hc : c < classes a) : col a c < a.b.Z :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr ((Nat.div_lt_iff_lt_mul a.b.hr).mpr
    ((Nat.div_lt_iff_lt_mul a.b.hr).mpr hc))

theorem col_eq {a : Ref.Core} {u z l r : Nat} (hz : z < 4) (hl : l < a.b.R) (hr : r < a.b.R) :
    col a (code a u z l r) = u := by
  rw [col,code,pair_fst hr,pair_fst hl,pair_fst hz]

def left (a : Ref.Core) (P : Prefixes) (x : Fields) (c i k : Nat) :=
  a.b.active P (a.b.anchor i) k &&
  decide (x.tag (a.b.anchor i) k = c/a.b.R/a.b.R ∧ a.b.fine P i k = c/a.b.R%a.b.R)
def right (a : Ref.Core) (P : Prefixes) (x : Fields) (c d j k : Nat) :=
  a.b.active P (a.b.anchor j) k &&
  decide (a.b.fine P j k = c%a.b.R ∧ x.position (col a c) (a.b.anchor j) k/a.b.E = d)

def matchAt (a : Ref.Core) (P : Prefixes) (c d i j k : Nat) :=
  left a P (describe a P) c i k && right a P (describe a P) c d j k

theorem match_iff {a : Ref.Core} {P : Prefixes} {i j k u z l r d : Nat}
    (hu : u < a.b.Z) (hz : z < 4) (hl : l < a.b.R) (hr : r < a.b.R) :
    matchAt a P (code a u z l r) d i j k ↔
      a.b.good P i j k ∧ a.free P (a.b.anchor i) k = false ∧
      a.choice P (a.b.anchor i) k = u ∧ a.shift P (a.b.anchor i) k = z ∧
      a.b.fine P i k = l ∧ a.b.fine P j k = r ∧
      rank a.b.p.D (delta a P u (a.b.anchor j)) k/a.b.E = d := by
  simp only [matchAt,left,right,col,pair_fst hz,describe,code,pair_fst hr,pair_fst hl,pair_snd hr,pair_snd hl,
    Bool.and_eq_true,decide_eq_true_eq,tag_iff hu hz,Frame.good,Frame.viable,Frame.source]
  grind

def matrix (f : Nat → Mask) : Matrix := fun i k => bit (f i k)
def L (a : Ref.Core) (P : Prefixes) (x : Fields) (c : Nat) := matrix (left a P x c)
def R (a : Ref.Core) (P : Prefixes) (x : Fields) (c d : Nat) := matrix (right a P x c d)

theorem matched {n : Nat} (F H : Nat → Mask) (i j : Nat) :
    0 < (entry n (matrix F) (matrix H) i j).toNat ↔
      ∃ k < n, (F i k && H j k) = true := by
  have he : entry n (matrix F) (matrix H) i j =
      (weight n (fun k => F i k && H j k) : Int) := by
    rw [entry,dot,weight,← Euclid.sum_nat]
    apply sumI_congr; intro k _
    simp only [matrix]
    cases F i k <;> cases H j k <;> rfl
  rw [he,Int.toNat_natCast]
  constructor
  · intro hh
    obtain ⟨k,hk,hv,_⟩ := Subset.ranked hh
    exact ⟨k,hk,hv⟩
  · rintro ⟨k,hk,he⟩
    exact Nat.zero_lt_of_lt (weight_strict (S := fun k => F i k && H j k) hk he)

end RangeMode.Dense
