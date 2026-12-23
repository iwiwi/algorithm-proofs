module

public import Fast.CFlexible

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F V X K R W : Type} [Field F] [Fintype K] [Fintype X]

theorem ad_blend (A : K → Mat F X X) (a : K → F) (M : Mat F X X) (i j : X) :
    bracket (blend a A) M i j = ∑ k, a k * bracket (A k) M i j := by
  simp only [bracket,blend_right,blend_left,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rfl

omit [Fintype K] in
theorem isolate (e : K → F) (he : Function.Injective e) (u v : K) :
    ∃ a b : F, a + b*e u = 1 ∧ (v ≠ u → a+b*e v = 0) := by
  by_cases h : v=u
  · exact ⟨1,0,by simp,fun hn => (hn h).elim⟩
  have h' := sub_ne_zero.mpr (he.ne (Ne.symm h))
  refine ⟨-(e u-e v)⁻¹*e v,(e u-e v)⁻¹,?_,fun _ => by ring⟩
  rw [neg_mul,neg_add_eq_sub,← mul_sub,inv_mul_cancel₀ h']

theorem isolate_eq (A : K → Mat F X X) (e : K → F) (u v : K)
    {a b : F} (ha : a+b*e u=1) (hb : v ≠ u → a+b*e v=0)
    {M : Mat F X X} (h : ∀ k, k ≠ u → k ≠ v → A k ⊚ M = M ⊚ A k) (i j : X) :
    a*bracket (blend (fun _ => 1) A) M i j +
      b*bracket (blend e A) M i j = bracket (A u) M i j := by
  classical
  rw [ad_blend,ad_blend,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_eq_single u]
  · rw [one_mul,← mul_assoc,← add_mul,ha,one_mul]
  · intro k _ hk
    rw [one_mul,← mul_assoc,← add_mul]
    by_cases h' : k=v
    · subst k
      rw [hb hk,zero_mul]
    rw [bracket,h k hk h',sub_self]
    simp
  simp

variable [Fintype V] [DecidableEq V] [Fintype R] [Fintype W]
  {T : Mat F R W} {M : Cells F V X} {c p : ℕ}

/-- On each block take a commutator with a possibly different letter.
Only two pencils of operators, shared across all blocks, are needed. -/
theorem Flexible.select (hm : Flexible T M c) (A : K → Mat F X X) (u : V → K)
    (e : K → F) (he : Function.Injective e)
    (hp : ∀ b, Encoded T (blend b A) p)
    (h : ∀ w v k, k ≠ u v → k ≠ u w → A k ⊚ M w v = M w v ⊚ A k) :
    Flexible T (fun w v => bracket (A (u v)) (M w v)) (4*(c+p)+3) := by
  choose a b ha hb using fun w v => isolate e he (u v) (u w)
  have hx := (hm.ad (hp fun _ => 1)).mix (hm.ad (hp e)) a b
  have eq : (fun w v i j => a w v * bracket (blend (fun _ => 1) A) (M w v) i j +
      b w v * bracket (blend e A) (M w v) i j) =
      fun w v => bracket (A (u v)) (M w v) := by
    funext w v i j
    exact isolate_eq _ _ _ _ (ha w v) (hb w v) (h w v) i j
  rw [eq] at hx
  exact hx.more (by omega)


theorem bracket_comm {A B N : Mat F X X} (ha : B ⊚ A = A ⊚ B)
    (hn : B ⊚ N = N ⊚ B) : B ⊚ bracket A N = bracket A N ⊚ B := by
  have e : B ⊚ bracket A N = (B ⊚ A) ⊚ N - (B ⊚ N) ⊚ A := by
    rw [mul_assoc',mul_assoc' B N]
    funext i j
    simp only [bracket,mul,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [e,ha,hn,mul_assoc',mul_assoc' N,hn,ha,← mul_assoc',← mul_assoc']
  funext i j
  simp only [bracket,mul,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

variable [DecidableEq X]

theorem Flexible.conjugate (hm : Flexible T M c) (h2 : (2:F) ≠ 0)
    (A : K → Mat F X X) (u : V → K)
    (e : K → F) (he : Function.Injective e)
    (hp : ∀ b, Encoded T (blend b A) p)
    (hs : ∀ k, A k ⊚ A k = idm F X)
    (ha : ∀ k d, A k ⊚ A d = A d ⊚ A k)
    (h : ∀ w v k, k ≠ u v → k ≠ u w → A k ⊚ M w v = M w v ⊚ A k) :
    Flexible T (fun w v => A (u v) ⊚ M w v ⊚ A (u v)) (32*(c+p+1)) := by
  have h1 := hm.select A u e he hp h
  have h2' := h1.select A u e he hp (fun w v k hv hw =>
    bracket_comm (ha _ _) (h w v k hv hw))
  have h3 := hm.mix h2' (fun _ _ => 1) (fun _ _ => -(2:F)⁻¹)
  have e : (fun w v i j => (1:F)*M w v i j + (-(2:F)⁻¹)*
      bracket (A (u v)) (bracket (A (u v)) (M w v)) i j) =
      (fun w v => A (u v) ⊚ M w v ⊚ A (u v)) :=
    funext fun w => funext fun v => twice h2 (hs _) _
  rw [e] at h3
  exact h3.more (by omega)


end Fast.Cascade
