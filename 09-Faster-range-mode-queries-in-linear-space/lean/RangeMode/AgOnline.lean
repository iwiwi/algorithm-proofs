module

public import RangeMode.AgAskRate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {A : List Nat} {a : Band.Params} {pre : State}
  {l z C D : Nat} {b : Block}

theorem Asks.answers (h : Asks Bulk.standard b C)
    (hd : queryBudget C≤D) (hs : Fine.Linked Bulk.standard A.length a)
    (hp : Installed A a pre) (hl : l<z) (hz : z≤A.length) :
    Answers b.program D A pre l z := by
  have hv := hp.start hs hl hz
  obtain ⟨u,hu,he⟩ := h (r:=(startQuery pre A.length l z).reg) hs (hp.memory hs) hp.pad
    rfl rfl rfl hl hz hv
  obtain ⟨k,hk,hf,hw,hk'⟩ := hu.finish hv
  have ht : k≤(C+1)*a.B := Nat.le_trans hk
    (by rw [Nat.succ_mul]; exact Nat.add_le_add_left a.bp _)
  have hm : (queryArena A.length a).hi≤pre.reg 0+D*parameter A.length := by
    rw [hp.length,←scale hs]
    have := query_linear a
    rw [hs.schedule.core] at this
    exact Nat.add_le_add_left (Nat.le_trans this (Nat.mul_le_mul_right _
      (Nat.le_trans (thirdBudget C) hd))) _
  refine ⟨k,⟨b.len,u,retained pre (pre.reg 0)⟩,hf,within_mono hw hm,?_,he,?_,
    rate_le ht hd hs.pace⟩
  · intro j hj i hi
    have hh := hk' j hj i (hp.length ▸ hi : i<kept A.length)
    exact hh.trans (ite_eq_left hi)
  rw [←scale hs]
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.le_trans (firstBudget _) hd))

/-- Uniform, exact, worst-case online query theorem, conditional only
on the indicated contents of the finished index. There is no oracle or
family of subprograms supplied with a query. -/
theorem online :
    ∃ ask D, 0<D ∧ ∀ {A : List Nat} {a : Band.Params} {pre : State},
      Fine.Linked Bulk.standard A.length a → Installed A a pre →
      ∀ l z, l<z → z≤A.length → Answers ask D A pre l z := by
  obtain ⟨b,C,h⟩ := ask Bulk.standard
  exact ⟨b.program,queryBudget C,Nat.lt_of_lt_of_le (Nat.succ_pos _) (firstBudget C),
    fun hs hp _ _ hl hz => h.answers (Nat.le_refl _) hs hp hl hz⟩

end RangeMode.AG
