module

public import RangeMode.FiberCodec

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Adaptive
variable {p : Panel}

theorem compression (z : Adaptive p) {k : Nat} (hk : k ≤ 2^(p.l+1)) (hp : 0 < z.S)
    (bad : ∀ m, p.valid m → ∃ vs, Short z.S k vs ∧ z.win k vs (z.seen m vs)) :
    p.w ≤ size z.S k := by
  classical
  have hw : 0 < p.w := Nat.lt_trans (by decide) p.hw
  let m : Nat → Data := lane p.w
  have hm (i : Nat) : p.valid (m i) := fun _ => Nat.mod_lt _ hw
  let v (i : Nat) := Classical.choose (bad _ (hm i))
  have hv (i : Nat) : Short z.S k (v i) ∧ z.win k (v i) (z.seen (m i) (v i)) :=
    Classical.choose_spec (bad _ (hm i))
  let b := p.w^(p.n-1)
  let key (i : Nat) := pair b (ticket z.S k (v i)) (z.payload k (v i) (m i) (hv i).2 hk)
  have ht (i : Nat) := payload_size (hm i) (hv i).2 hk
  have hq : p.w^p.n ≤ size z.S k*b := by
    have hi : total (p.w^p.n) (fun _ => bit true) = p.w^p.n := by
      rw [total_const]; exact Nat.mul_one _
    rw [← hi]
    apply Mix.injective_count (key := key)
      (fun i _ => pair_lt (ticket_lt (hv i).1 hp) (ht i).1)
    intro i hi j hj _ _ he
    obtain ⟨he,hg⟩ := pair_eq (ht i).1 (ht j).1 he
    have he' := ticket_eq (hv i).1 (hv j).1 hp he
    apply digit_ext hi hj
    have hh : z.win k (v i) (z.seen (m j) (v i)) := he'.symm ▸ (hv j).2
    have hd : z.payload k (v i) (m j) hh hk = z.payload k (v j) (m j) (hv j).2 hk := by
      congr
    have hg' : z.payload k (v i) (m i) (hv i).2 hk = z.payload k (v i) (m j) hh hk :=
      hg.trans hd.symm
    exact payload_eq (hm i) (hm j) hg'
  have he : p.w^p.n = p.w*b := by
    unfold b; rw [← Nat.pow_succ',show (p.n-1).succ=p.n by have := (ht 0).2; omega]
  rw [he] at hq
  exact Nat.le_of_mul_le_mul_right hq (Nat.pow_pos hw)

/-- With sufficiently wide words a second probe chosen from the first
word is still subject to Moore-type growth. -/
theorem barrier (z : Adaptive p) {r k d : Nat} (hr : 3*r+1 < k)
    (hk : k ≤ 2^(p.l+1)) (hw : size z.S k < p.w) :
    p.q ≤ d*z.S ∨ (d-1)^r ≤ z.S := by
  by_cases hd : p.q ≤ d*z.S
  · exact Or.inl hd
  right
  apply Nat.le_of_not_gt
  intro hs
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) (z.fl 0 (by omega))
  exact Nat.not_le.mpr hw (z.compression hk hp
    (fun m hm => z.witness m hm hr (Nat.lt_of_not_ge hd) hs))

theorem third (z : Adaptive p) {a : Nat} (ha : p.k ≤ 2^a)
    (hl : 3*(a*p.t)+1 < 2^(p.l+1))
    (hw : size p.q (3*(a*p.t)+2) ≤ p.w) : p.q ≤ 3*z.S := by
  by_cases h : p.q ≤ 3*z.S
  · exact h
  have he : size z.S (3*(a*p.t)+2) < p.w := by
    apply Nat.lt_of_lt_of_le _ hw
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
  rcases z.barrier (d := 3) (r := a*p.t) (by omega) hl he with h'|h'
  · exact h'
  have hu : p.q ≤ 2^(a*p.t) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left ha p.t
  change 2^(a*p.t) ≤ z.S at h'
  omega

end Adaptive

end RangeMode.Fiber
