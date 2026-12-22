module

public import RangeMode.MeetCut

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Bundle

theorem hit {p : Bundle} {S T : Mask} {x y : Vec} {k : Nat}
    (hk : k < p.span) (he : p.shared S T x y k) :
    ∃ i < p.groups, ∃ j < (p.bins S x i).n,
      (p.bins S x i).key j = k ∧ (p.bins T y i).has ((p.bins S x i).token j) := by
  let i := k/p.width
  let u := k%p.width
  have hp : 0 < p.width := Nat.pow_pos p.tp
  have hi : i < p.groups := (Nat.div_lt_iff_lt_mul hp).mpr hk
  have hu : u < p.width := Nat.mod_lt _ hp
  have hm : i*p.width+u=k := Nat.div_add_mod' _ _
  obtain ⟨hh,hx⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  have hs : p.part S i u := by simp [part,hm,ha]
  have ht : p.part T i u := by simp [part,hm,hb]
  let j := weight u (p.part S i)
  let l := weight u (p.part T i)
  have hj : p.slot S i j=u := Subset.nth_at hu hs
  have hl : p.slot T i l=u := Subset.nth_at hu ht
  refine ⟨i,hi,j,weight_strict hu hs,?_,(Items.exists_iff ..).mpr
    ⟨l,weight_strict hu ht,decide_eq_true ?_⟩⟩
  · simp [bins,place,hj,hm]
  · simp only [bins,hj,hl,place,hm,of_decide_eq_true hx]

def store (p : Bundle) (S : Mask) (x : Vec) := p.record (p.bins S x)
def choose (p : Bundle) (S T : Mask) (x y : Vec) := p.seed (p.bins S x) (p.bins T y)

theorem within (p : Bundle) : p.size ≤ p.B*p.Z^25 :=
  Nat.mul_le_mul p.count_le p.words_le

/-- Exact intersections of two short lists with word tokens.
The scores can be evaluated by a separate accessor. -/
theorem run_ok {p : Bundle} {S T : Mask} {x y : Vec} {a b : Mem}
    (hs : weight p.span S ≤ 9*p.B*p.t) (ht : weight p.span T ≤ 9*p.B*p.t)
    (hc : weight p.span (p.shared S T x y) ≤ 8*p.B)
    (ha : Agrees p.size a (p.store S x)) (hb : Agrees p.size b (p.store T y)) (f : Vec) :
    let v := p.run a b (p.choose S T x y) f
    v.time ≤ 120000000*p.B ∧ ∀ k < p.span, p.shared S T x y k → f k ≤ f v.val := by
  have hh : p.budget (p.bins S x) (p.bins T y) := by
    rw [← p.split_sum] at hc
    exact Nat.le_trans (total_le (fun i _ => p.shared_bound S T x y i)) hc
  refine ⟨time (valid_bins hs _) (valid_bins ht _) hh ha hb f,?_⟩
  intro k hk he
  obtain ⟨i,hi,j,hj,hk',hg⟩ := hit hk he
  rw [← hk']
  exact exact (valid_bins hs _) (valid_bins ht _) ha hb f hi hj hg

end Bundle

end RangeMode.Meet
