module

public import RangeMode.Asymptotic

@[expose] public section

/-! Main high-space theorem, in the array-and-charged-word-operations model.
For any u>0 and any sufficiently small positive rational δ=a/K,
S=O(n^(2-δ)), T=O(n^(δ/u)), online. The statement uses integer
powers. This file does not identify the algorithm with a RAM program. -/
namespace RangeMode
open Shape Thin Plan

def Truncate (size : Nat) (m : Mem) : Mem := fun i => if i < size then m i else 0

theorem truncate_agrees (size : Nat) (m : Mem) : Agrees size (Truncate size m) m :=
  fun _ hi => ite_eq_left hi

def CertifiedQuery (z : Shape) (n : Nat) : Prop :=
  ∀ (A : List Nat), A.length = n → ∀ l r, l < r → r ≤ n →
    let out := z.online (Truncate z.bodyWords (z.preprocess A)) l r
    Exact A l r out.val ∧ out.time ≤ z.time

theorem fits_certified {z : Shape} {n : Nat} (hf : z.Fits n) : CertifiedQuery z n := by
  intro A hn l r hl hr
  subst n
  exact ⟨Shape.online_exact hf (truncate_agrees _ _) hl hr, z.online_time _ _ _⟩

theorem plan_for_size {H u a K n : Nat}
    (hu : 0 < u) (hp : 0 < H) (ha : 0 < a)
    (hspace : 100 * (2^(16*H+3)) * a ≤ K)
    (hsave : (120*H)^(2*u) ≤ 2^H)
    (hn : cutoff (K*H) u ≤ n) :
    let p := choosePlan n H a K hp
    p.ThinEnough ∧ p.L+1 ≤ p.d ∧ p.shape.Fits n ∧ p.N ≤ 2*n ∧
      p.shape.words * p.d ≤ 82*(p.N*p.N) ∧ p.shape.time^u ≤ p.d ∧
      p.d^K ≤ p.N^a ∧ p.N^a ≤ (2^H * p.d)^K := by
  let p := choosePlan n H a K hp
  obtain ⟨hk,ht,hlo,hhi⟩ := geometric (n := n) hp ha hspace
  obtain ⟨hpos,hsize,hpow⟩ := large hu (Nat.mul_pos hk hp) hn
  have hq : 2^(p.L/(K*H)) ≤ p.d := Nat.pow_le_pow_right (by decide)
    (choice_bounds (n := n) hp ha hk).2.2
  have hbig : p.L+1 ≤ p.d := Nat.le_trans hsize hq
  have hn' : p.N ≤ 2*n := by
    change 2^(n.log2+1) ≤ 2*n
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hpos))
  exact ⟨ht,hbig,fits ht Nat.lt_log2_self,hn',space_bound ht hbig,
    time_saving ht hbig hsave (Nat.le_trans hpow hq),hlo,hhi⟩

theorem general_tradeoff_explicit {u H a K : Nat}
    (hu : 0 < u) (hp : 0 < H) (ha : 0 < a)
    (hspace : 100 * (2^(16*H+3)) * a ≤ K)
    (hsave : (120*H)^(2*u) ≤ 2^H) :
    ∀ n ≥ cutoff (K*H) u, ∃ z : Shape,
      CertifiedQuery z n ∧
      z.words^K * n^a ≤ (328*2^H)^K * n^(2*K) ∧
      z.time^(u*K) ≤ (2*n)^a := by
  intro n hn
  let p := choosePlan n H a K hp
  obtain ⟨_,_,hf,hn',hs,ht,hlo,hhi⟩ := plan_for_size hu hp ha hspace hsave hn
  have hnN : n ≤ p.N := Nat.le_of_lt hf.size
  refine ⟨p.shape, fits_certified hf, ?_, ?_⟩
  · have hsize : p.shape.words * p.d ≤ 328*n^2 := by
      apply Nat.le_trans hs
      apply Nat.le_trans (Nat.mul_le_mul_left 82 (Nat.mul_le_mul hn' hn'))
      rw [Nat.pow_two]
      exact Nat.le_of_eq (by grind)
    calc
      _ ≤ p.shape.words^K * (2^H*p.d)^K :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left hnN _) hhi)
      _ = ((p.shape.words * p.d) * 2^H)^K := by rw [← Nat.mul_pow]; congr 1; grind
      _ ≤ ((328*n^2)*2^H)^K := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hsize) _
      _ = _ := by
        rw [Nat.pow_mul n, ← Nat.mul_pow]
        exact congrArg (fun q => q^K) (by grind)
  · rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left ht _) (Nat.le_trans hlo (Nat.pow_le_pow_left hn' _))

/-- For every fixed power u, ST^u can beat quadratic by a polynomial
    factor at some high-space point. For instance apply this theorem at
    power 2u and combine the two inequalities. -/
theorem general_tradeoff {u : Nat} (hu : 0 < u) :
    ∃ b > 0, ∀ a > 0, ∀ K ≥ b*a, ∃ C n₀ : Nat,
      ∀ n ≥ n₀, ∃ z : Shape, CertifiedQuery z n ∧
        z.words^K * n^a ≤ C * n^(2*K) ∧ z.time^(u*K) ≤ (2*n)^a := by
  obtain ⟨hp,hs⟩ := parameter_exists u hu
  let H := (2:Nat)^(16*u)
  refine ⟨100*(2^(16*H+3)), Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), ?_⟩
  intro a ha K hK
  exact ⟨_, _, general_tradeoff_explicit hu hp ha hK hs⟩

end RangeMode
