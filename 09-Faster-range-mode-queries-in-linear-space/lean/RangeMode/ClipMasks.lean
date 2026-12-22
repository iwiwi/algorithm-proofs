module

public import RangeMode.ClipBatch

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Kit

def many (p : Kit) (S : Mask) := weight p.span S ≤ 72*(p.z.scale*(p.B*p.t))
def few (p : Kit) (F : Mask) := zeta p.d*weight p.span F ≤ p.B*p.t
def cost (p : Kit) (S T F : Mask) (x y : Vec) (s : Nat) :=
  p.bill (p.bins S x) (p.bins T y) (p.bins F x) s
def first (p : Kit) (S : Mask) (x : Vec) := p.table (p.bins S x)
def third (p : Kit) (F : Mask) (x : Vec) (s : Nat) := p.tape (p.bins F x) s

theorem pieces (p : Kit) (S : Mask) (x : Vec) (i : Nat) :
    p.small (p.bins S x i) := by
  refine ⟨Subset.weight_bound ..,?_⟩
  intro j hj
  exact Nat.lt_of_lt_of_le (pair_lt (Subset.nth_correct (f := p.part S i)
    (n := p.width) (j := j) hj).1 (Nat.mod_lt _ p.base_pos)) p.width_small

theorem largeList {p : Kit} {S : Mask} (h : p.many S) (x : Vec) : p.heavy (p.bins S x) := by
  refine ⟨fun i _ => p.pieces S x i,?_⟩
  exact Nat.le_trans (Nat.le_of_eq (p.split_sum S)) h

theorem smallList {p : Kit} {F : Mask} (h : p.few F) (x : Vec) : p.light (p.bins F x) := by
  refine ⟨fun i _ => p.pieces F x i,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_eq (p.split_sum F))) h

theorem tests {p : Kit} {S T F : Mask} (h : p.many S) (ht : p.many T) (hf : p.few F)
    (x y : Vec) : p.Tests (p.bins S x) (p.bins T y) (p.bins F x) := by
  refine ⟨largeList h x,largeList ht y,smallList hf x,?_⟩
  intro i _
  apply Nat.le_trans (p.shared_bound S F x x i)
  exact count_le (fun _ _ he => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2)

theorem average {p : Kit} {S T F : Mask} (h : p.many S) (ht : p.many T) (hf : p.few F)
    (x y : Vec) :
    total p.seeds (p.cost S T F x y) ≤
      p.seeds*(512*(146*(p.B*p.t)+p.t*weight p.span (p.shared S T x y))) := by
  apply Nat.le_trans (mean (tests h ht hf x y))
  have hh : p.common (p.bins S x) (p.bins T y) ≤ weight p.span (p.shared S T x y) := by
    rw [← p.split_sum]
    exact total_le (fun i _ => p.shared_bound S T x y i)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hh) _))

theorem present {p : Kit} {S F : Mask} {x : Vec} {i j : Nat}
    (hj : j < (p.bins S x i).n) (hf : F ((p.bins S x i).key j)) :
    (p.bins F x i).has ((p.bins S x i).token j) := by
  let u := p.slot S i j
  have hu : u < p.width := (Bundle.member hj).1
  have he : p.part F i u := hf
  have hl : weight u (p.part F i) < (p.bins F x i).n := weight_strict hu he
  have hh : p.slot F i (weight u (p.part F i)) = p.slot S i j := Subset.nth_at hu he
  apply (Items.exists_iff ..).mpr
  refine ⟨_,hl,decide_eq_true ?_⟩
  simp only [Bundle.bins,Bundle.place,hh]

end Kit

end RangeMode.Clip
