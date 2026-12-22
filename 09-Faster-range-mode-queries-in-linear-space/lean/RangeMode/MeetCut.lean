module

public import RangeMode.MeetBundle

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Bundle

def width (p : Bundle) := p.t^5
def span (p : Bundle) := p.groups*p.width
def base (p : Bundle) := 2^(2*p.t)
def part (p : Bundle) (S : Mask) (i : Nat) := fun k => S (i*p.width+k)
def slot (p : Bundle) (S : Mask) (i j : Nat) := Subset.nth p.width (p.part S i) j
def place (p : Bundle) (S : Mask) (i j : Nat) := i*p.width+p.slot S i j
def bins (p : Bundle) (S : Mask) (x : Vec) : Lists := fun i => {
  n := weight p.width (p.part S i)
  token := fun j => pair p.base (p.slot S i j) (x (p.place S i j)%p.base)
  key := p.place S i }

theorem span_eq (p : Bundle) : p.span = p.B*p.t^4 := by
  rw [span,width,show p.t^5=p.t*p.t^4 from Nat.pow_succ',← Nat.mul_assoc,p.count]

theorem base_pos (p : Bundle) : 0 < p.base := Nat.pow_pos (by decide)

theorem width_small (p : Bundle) : p.width*p.base ≤ 2^p.b := by
  have ht : 8*p.r ≤ p.t := (p.index 0).tall
  rw [width,base,Atlas.b]
  conv => lhs; lhs; rw [Atlas.t,← Nat.pow_mul]
  rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem split_sum (p : Bundle) (S : Mask) :
    total p.groups (fun i => weight p.width (p.part S i)) = weight p.span S := by
  rw [span,← Sift.row_sum]
  exact total_congr (fun _ _ => (Sift.row_count ..).symm)

theorem valid_bins {p : Bundle} {S : Mask} (h : weight p.span S ≤ 9*p.B*p.t)
    (x : Vec) : p.good (p.bins S x) := by
  refine ⟨fun i _ => ⟨Subset.weight_bound ..,?_⟩,?_⟩
  · intro j hj
    exact Nat.lt_of_lt_of_le (pair_lt (Subset.nth_correct (f := p.part S i)
      (n := p.width) (j := j) hj).1 (Nat.mod_lt _ p.base_pos)) p.width_small
  · exact Nat.le_trans (Nat.le_of_eq (p.split_sum S)) h

theorem member {p : Bundle} {S : Mask} {x : Vec} {i j : Nat}
    (hj : j < (p.bins S x i).n) :
    p.slot S i j < p.width ∧ S (p.place S i j) ∧
    weight (p.slot S i j) (p.part S i) = j :=
  Subset.nth_correct (f := p.part S i) (n := p.width) hj

def shared (p : Bundle) (S T : Mask) (x y : Vec) : Mask :=
  fun k => S k && T k && decide (x k%p.base = y k%p.base)

theorem shared_bound (p : Bundle) (S T : Mask) (x y : Vec) (i : Nat) :
    (p.bins S x i).trueHits (p.bins T y i) ≤ weight p.width (p.part (p.shared S T x y) i) := by
  apply count_image (p.slot S i)
  · intro j hj he
    obtain ⟨h₁,h₂,_⟩ := member hj
    obtain ⟨l,hl,hg⟩ := (Items.exists_iff ..).mp he
    obtain ⟨hu,hv⟩ := Fiber.pair_eq (Nat.mod_lt (y (p.place T i l)) p.base_pos)
      (Nat.mod_lt (x (p.place S i j)) p.base_pos) (of_decide_eq_true hg)
    change p.slot T i l = p.slot S i j at hu
    have hh := (member hl).2.1
    have hq : p.place T i l = p.place S i j := by rw [place,place,hu]
    rw [hq] at hh hv
    exact ⟨h₁,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₂,hh⟩,decide_eq_true hv.symm⟩⟩
  · intro j hj l hl _ _ he
    have hh := (member hj).2.2
    rw [he,(member hl).2.2] at hh
    exact hh.symm

end Bundle

end RangeMode.Meet
