module

public import RangeMode.MeetKeep

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Items

theorem one_hash {l r : Items} {p : Shape} {k i : Nat}
    (hl : ∀ j < l.n, l.token j < 2^p.b) (hr : r.fits p) (hk : k < l.n) (hi : i < p.depth) :
    2^(2*i) * weight p.seeds (fun s => r.find p s i (p.val s l.token i k)) ≤
      p.seeds * (2^(2*i) * bit (r.has (l.token k)) + 6) := by
  have hh := p.reg (Nat.le_of_lt_succ hi)
  by_cases he : r.has (l.token k)
  · rw [bit_eq he,Nat.mul_one]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Subset.weight_bound ..))
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  let u (j s : Nat) := decide (p.val s r.token i j = p.val s l.token i k)
  have hu (j : Nat) (hj : j < r.n) :
      weight p.seeds (u j) ≤ 6*2^(2*p.b-(p.bits+2*i)) :=
    collision hh (hr.2 j hj) (hl k hk)
      (fun h => he ((r.exists_iff _).mpr ⟨j,hj,decide_eq_true h⟩))
  have hv : weight p.seeds (fun s => r.find p s i (p.val s l.token i k)) ≤
      weight p.seeds (fun _ => false) + r.n * (6*2^(2*p.b-(p.bits+2*i))) :=
    Sweep.union_le u (fun s _ h => Or.inr ((r.exists_iff _).mp h)) hu
  have hz : weight p.seeds (fun _ => false) = 0 := by simp [weight,bit,total_const]
  rw [hz,Nat.zero_add] at hv
  simp only [bit,he,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.zero_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hv
    (Nat.mul_le_mul_right _ hr.1)))
  have ht : 2^(2*p.b-(p.bits+2*i))*2^p.bits*2^(2*i)=p.seeds := by
    rw [← Nat.pow_add,← Nat.pow_add,Shape.seeds,
      show 2*p.b-(p.bits+2*i)+p.bits+2*i=2*p.b by omega]
  rw [← ht,Shape.m]
  exact Nat.le_of_eq (by ac_rfl)

theorem many {l r : Items} {p : Shape} {i : Nat}
    (hl : ∀ j < l.n, l.token j < 2^p.b) (hr : r.fits p) (hi : i < p.depth) :
    2^(2*i)*total p.seeds (fun s => l.hits r p s i) ≤
      p.seeds * (2^(2*i)*l.trueHits r + 6*l.n) := by
  have he := total_le (n := l.n) (fun k hk => one_hash hl hr hk hi)
  simp only [total_scale,total_add,total_const,weight] at he
  unfold hits weight
  rw [total_flip]
  apply Nat.le_trans he
  rw [Nat.mul_comm l.n 6]
  exact Nat.le_refl _

theorem rapid {l r : Items} {p : Shape} {i : Nat}
    (hl : l.fits p) (hr : r.fits p) (hi : i < p.depth) :
    2^(2*i)*total p.seeds (fun s => l.hits r p s i) ≤
      p.seeds * (2^(2*i)*l.trueHits r + 6*p.m) := by
  exact Nat.le_trans (many hl.2 hr hi) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl.1) _))

theorem aggregate {l r : Items} {p : Shape} {i : Nat}
    (hl : l.fits p) (hr : r.fits p) (hi : i < p.depth) :
    2^i*total p.seeds (fun s => l.hits r p s i) ≤
      p.seeds * (2^i*l.trueHits r + 6*p.m) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := i))
  rw [← Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul,Nat.mul_left_comm _ p.seeds,Nat.mul_add,
    ← Nat.mul_assoc,← Nat.pow_add,← Nat.two_mul]
  exact Nat.le_trans (rapid hl hr hi) (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) _))

end Items

end RangeMode.Meet
