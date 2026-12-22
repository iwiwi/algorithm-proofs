module

public import RangeMode.MeetShape

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

/- Leave one spare position for each possible initial hash.
The resulting positions are ordered by the full projection. -/
namespace Shape

def val (p : Shape) (s : Nat) (x : Vec) (i k : Nat) :=
  hash p.b (p.bits+2*i) s (x k)

def order (p : Shape) (s : Nat) (x : Vec) (k : Nat) : Int :=
  (s*x k % 2^(2*p.b) : Nat)

def which (p : Shape) (s : Nat) (x : Vec) (k : Nat) := Dense.rank p.m (p.order s x) k
def pos (p : Shape) (s : Nat) (x : Vec) (k : Nat) :=
  p.which s x k + p.val s x 0 k

theorem base_lt (p : Shape) (s : Nat) (x : Vec) (k : Nat) : p.val s x 0 k < p.m :=
  by simpa [val,m] using hash_bound (p.reg (Nat.zero_le _)) s (x k)

theorem pos_lt {p : Shape} {k : Nat} (hk : k < p.m) (s : Nat) (x : Vec) :
    p.pos s x k < p.P := by
  have := (Dense.rank_eq hk (p.order s x)).1
  have := p.base_lt s x k
  unfold P pos which; omega

theorem refine {p : Shape} (s : Nat) (x : Vec) {i : Nat} (hi : i ≤ p.r) (k : Nat) :
    p.val s x i k / 2^(2*i) = p.val s x 0 k := by
  have := p.reg hi
  rw [val,val,Deep.hash,Deep.hash,short,short,Nat.div_div_eq_div_mul,← Nat.pow_add,
    show 2*p.b-(p.bits+2*i)+2*i=2*p.b-(p.bits+2*0) by omega]

theorem val_mono {p : Shape} {s : Nat} {x : Vec} {k l : Nat} (hk : k < p.m) (hl : l < p.m)
    (h : p.which s x k ≤ p.which s x l) (i : Nat) :
    p.val s x i k ≤ p.val s x i l := by
  rcases Nat.eq_or_lt_of_le h with he|he
  · have ha := (Dense.rank_eq hk (p.order s x)).2
    unfold which at he
    rw [he,(Dense.rank_eq hl _).2] at ha
    rw [ha]; exact Nat.le_refl _
  have hh := Dense.rank_mono (f := p.order s x) hk hl he
  apply Nat.div_le_div_right
  exact Int.ofNat_le.mp hh

theorem order_pos {p : Shape} {s : Nat} {x : Vec} {k l : Nat}
    (hk : k < p.m) (hl : l < p.m) (h : p.pos s x k ≤ p.pos s x l) :
    p.which s x k ≤ p.which s x l := by
  apply Nat.le_of_not_gt; intro hh
  have := val_mono hl hk (Nat.le_of_lt hh) 0
  unfold pos at h; omega

theorem unique {p : Shape} {s : Nat} {x : Vec} {k l : Nat}
    (hk : k < p.m) (hl : l < p.m) (h : p.pos s x k = p.pos s x l) : k=l := by
  have he := Nat.le_antisymm (order_pos hk hl (Nat.le_of_eq h))
    (order_pos hl hk (Nat.le_of_eq h.symm))
  have ha := (Dense.rank_eq hk (p.order s x)).2
  unfold which at he
  rw [he,(Dense.rank_eq hl _).2] at ha
  exact ha.symm

theorem stretch {p : Shape} {s : Nat} {x : Vec} {k l i : Nat} (hi : i ≤ p.r)
    (hk : k < p.m) (hl : l < p.m) :
    p.val s x i k ≤ p.val s x i l +
      (p.pos s x k-p.pos s x l)*2^(2*i) := by
  by_cases h : p.pos s x k ≤ p.pos s x l
  · exact Nat.le_trans (val_mono hk hl (order_pos hk hl h) i) (Nat.le_add_right ..)
  have hn : p.which s x l < p.which s x k := by
    apply Nat.lt_of_not_ge
    intro he
    have := val_mono hk hl he 0
    unfold pos at h; omega
  have hd : p.val s x 0 k + 1 ≤ p.val s x 0 l + (p.pos s x k-p.pos s x l) := by
    unfold pos; omega
  have hh := Nat.mul_le_mul_right (2^(2*i)) hd
  rw [Nat.add_mul,Nat.add_mul] at hh
  have hm : p.val s x i k < (p.val s x 0 k + 1)*2^(2*i) :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by rw [refine s x hi]; omega)
  have ht : p.val s x 0 l * 2^(2*i) ≤ p.val s x i l := by
    rw [← refine s x hi]; exact Nat.div_mul_le_self _ _
  rw [Nat.add_mul] at hm; omega

end Shape

end RangeMode.Meet
