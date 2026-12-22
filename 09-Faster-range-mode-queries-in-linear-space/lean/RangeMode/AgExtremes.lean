module

public import RangeMode.AgShortRun

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {A : List Nat} {a : Band.Params} {p : State}
  {l z C D K n k : Nat} {b : Block}

theorem width_one (n : Nat) : 1<2^Concrete.width n :=
  Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.mul_pos (by decide : 0<20) (Nat.succ_pos _)))

theorem finite_bound (f : Nat → Nat) (N : Nat) : ∃ D : Nat, ∀ n<N, f n≤D := by
  induction N with
  | zero => exact ⟨0,by intro n hn; omega⟩
  | succ j ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨max D (f j),?_⟩
    intro n hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|h
    · exact Nat.le_trans (hD n h) (Nat.le_max_left ..)
    subst n; exact Nat.le_max_right ..

theorem parameter_pos (n : Nat) : 0<parameter n := Nat.pow_pos (by decide)

def shortRate (K n : Nat) :=
  let t := K+6+shortQuery n+1
  Concrete.cap n + t + t^2*(n.log2+1)^4

theorem short_estimate (h : shortRate K n ≤ D) (hn : 0<n)
    (hk : k≤K+6+shortQuery n+1) :
    Concrete.cap n ≤ D*parameter n ∧ k≤D*parameter n ∧ Rate D n k := by
  have hh := Nat.le_mul_of_pos_right D (parameter_pos n)
  have hg := Nat.le_mul_of_pos_right D hn
  have hf := Nat.le_mul_of_pos_right (D*n) (Nat.succ_pos (n.log2+1).log2)
  unfold shortRate at h; dsimp only at h
  refine ⟨by omega,by omega,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2))
    (Nat.le_trans (by omega : _≤D) (Nat.le_trans hg hf))

theorem ShortIndex.answers (h : ShortIndex A p)
    (hs : A.length<2^K) (hd : shortRate K A.length≤D) (b : Block)
    (hl : l<z) (hz : z≤A.length) : Answers (bySize K b initAsk).program D A p l z := by
  have hv := h.start hl hz
  obtain ⟨u,hu,he⟩ := h.go hl hz
  have hh := hu.below hv.1 (width_one _) rfl rfl hs b
  obtain ⟨k,hk,hf,hw,hk'⟩ := hh.finish hv
  obtain ⟨h₁,h₂,h₃⟩ := short_estimate hd (by omega) hk
  refine ⟨k,_,hf,within_mono hw (Nat.le_trans h₁ (Nat.le_add_left ..)),?_,he,h₂,h₃⟩
  intro j hj i hi
  exact (hk' j hj i (h.length ▸ hi : i<32*A.length)).trans (ite_eq_left hi)

end RangeMode.AG
