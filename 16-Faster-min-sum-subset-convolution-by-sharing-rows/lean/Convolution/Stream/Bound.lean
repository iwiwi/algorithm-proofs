module

public import Convolution.Stream.Cost

@[expose] public section
set_option autoImplicit false

namespace MSSC

theorem Stages.unique {p : Schedule} {m b d t t' s s' : Nat} {f g h h' : List Int}
    (ha : Stages p m b d f g h t s) (hc : Stages p m b d f g h' t' s') : h = h' :=
  Option.some.inj ((ha.evaluates (t+t') (by omega)).symm.trans
    (hc.evaluates (t+t') (by omega)))

namespace Halves

theorem scale_power (e : Nat) :
    ∃ k, ∀ n b : Nat, (n+1)*scale e n b*5 ≤ (n+b+2)^k := by
  have h := Poly.base (fun x : Nat => x)
  have v := h.add (.const 2)
  have ha := ((h.add (.const 1)).mul (((Poly.const 128).mul (v.pow 3)).add
    ((Poly.const 32).mul (v.pow e)))).mul (.const 5)
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun n b => Nat.le_trans
    (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right (scale e n b) (by omega))) (hk (n+b))⟩

theorem wrap {d e n b t x y k : Nat} (hd : d ≤ n)
    (hk : (n+1)*scale e n b*5 ≤ (n+b+2)^k)
    (ht : t ≤ (d+1)*(scale e n b*x)) (hx : x ≤ 5*y) :
    t ≤ (n+b+2)^k*y := by
  apply Nat.le_trans ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hk)
  rw [Nat.mul_assoc _ 5,Nat.mul_assoc (n+1)]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hx)

end Halves

/-- Accuracy, concrete interpreter, worst-case work and peak space
with only the least significant ⌊149n/222⌋ bits passed to the leaf program. -/
theorem stream_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Stages (.localRun algorithm) (kept n) b (n-kept n) f g h t s ∧
      t ≤ (n+b+2)^e*(streamRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, stream (.localRun algorithm) fuel (kept n) b (n-kept n) f g = some h) ∧
      ∀ y t' s', Stages (.localRun algorithm) (kept n) b (n-kept n) f g y t' s' → y = h := by
  obtain ⟨e,he⟩ := Halves.solved
  obtain ⟨k,hk⟩ := Halves.scale_power e
  refine ⟨k,?_⟩
  intro n b f g hf hg fu gu
  have heq := Nat.add_sub_of_le (kept_le n)
  obtain ⟨h,t,s,hc,hw,ht,hs⟩ := he (kept n) n (n-kept n) b f g (Nat.le_of_eq heq)
    (by rw [heq]; exact ⟨hf,fu⟩) (by rw [heq]; exact ⟨hg,gu⟩)
  rw [heq] at hc
  refine ⟨h,t,s,hc,hw,Halves.wrap (Nat.sub_le ..) (hk n b) ht ?_,
    Halves.wrap (Nat.sub_le ..) (hk n b) hs ?_,hw.evaluates,fun _ _ _ w => w.unique hw⟩
  · exact Nat.le_trans (Halves.time_bound rfl heq) (Nat.mul_le_mul_right _ (by decide))
  · unfold Halves.live
    have := kept_space n
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega

end MSSC
