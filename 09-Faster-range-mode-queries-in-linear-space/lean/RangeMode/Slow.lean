module

public import RangeMode.Scores

@[expose] public section

namespace RangeMode.Patch

theorem bounded_term {e x z : Nat} (hx : x < 2^e) (hz : z < radix e) :
    2*x*z ≤ cap e := by
  rw [cap_eq,Nat.pow_two]
  have hh : 2*x ≤ radix e := Nat.mul_le_mul_left _ (Nat.le_of_lt hx)
  exact Nat.mul_le_mul hh (Nat.le_of_lt hz)

theorem vary_mono {e a b z : Nat} (g : Nat → Nat)
    (hg : ∀ k, g k < 2^e) (hz : z < radix e) (h : a ≤ b) :
    varyingDigit e a (g a) z ≤ varyingDigit e b (g b) z := by
  by_cases he : a = b
  · rw [he]; exact Nat.le_refl _
  have hh := Nat.mul_le_mul_left (cap e) (show a+1 ≤ b by omega)
  rw [Nat.mul_succ] at hh
  have hv := bounded_term (hg a) hz
  unfold varyingDigit; omega

theorem lhs_mono (E : List Nat) {i i' : Nat} (h : i ≤ i') (z : Nat) :
    lhs E i z ≤ lhs E i' z := by
  induction E generalizing i i' z with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    rw [lhs,lhs]
    exact Nat.add_le_add (vary_mono (fun k => k%2^e)
      (fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (radix_pos e)) h)
      (ih (Nat.div_le_div_right h) _)

theorem rhs_mono (E : List Nat) {j j' : Nat} (h : j ≤ j') (z : Nat) :
    rhs E j z ≤ rhs E j' z := by
  induction E generalizing z with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    rw [rhs,rhs]
    exact Nat.add_le_add (vary_mono (rev e) (rev_lt e)
      (Nat.mod_lt _ (radix_pos e)) (Nat.div_le_div_right h)) (ih _)

/-- Each expensive digit changes slowly when moving either endpoint. -/
def Slow (a : Nat) : List Nat → Prop
  | [] => True
  | e::E => 2*e ≤ a+2 ∧ 2*e ≤ width E+2 ∧ Slow (a+e) E

theorem cap_bound {e a : Nat} (h : 2*e ≤ a+2) : cap e ≤ 16*2^a := by
  unfold cap
  rw [← Nat.pow_mul,Nat.mul_comm e]
  have he := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.pow_add] at he
  exact Nat.le_trans he (Nat.le_of_eq (by grind))

theorem digit_bound {q e a i x z : Nat} (he : 2*e ≤ a+2)
    (h : 2^a ≤ q) (hi : 2^a*i ≤ q) (hx : x < 2^e) (hz : z < radix e) :
    varyingDigit e i x z ≤ 32*q := by
  have hc := cap_bound he
  have hh := bounded_term hx hz
  have hm := Nat.mul_le_mul_right i hc
  rw [Nat.mul_assoc] at hm
  unfold varyingDigit; omega

theorem rest_bound {a e q : Nat} {E : List Nat}
    (hn : 2^a * period (e::E) ≤ q) :
    2^(a+e) * period E ≤ q ∧ 2^a ≤ q ∧ period E ≤ q := by
  have he : 2^(a+e) * period E ≤ q := by
    rw [Nat.pow_add,Nat.mul_assoc]; rwa [step_period] at hn
  exact ⟨he, Nat.le_trans (Nat.le_mul_of_pos_right _ (period_pos _)) hn,
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) he⟩

theorem lhs_bound {a q : Nat} {E : List Nat}
    (hs : Slow a E) (hn : 2^a * period E ≤ q)
    {i : Nat} (hi : 2^a*i ≤ q) (z : Nat) :
    lhs E i z ≤ E.length*(32*q) := by
  induction E generalizing a i z with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    rw [Slow] at hs
    have hh : 2^(a+e) * (i/2^e) ≤ q := by
      rw [Nat.pow_add,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) hi
    obtain ⟨h1,h2,_⟩ := rest_bound hn
    rw [lhs,List.length_cons,Nat.succ_mul,Nat.add_comm (E.length*(32*q))]
    exact Nat.add_le_add (digit_bound hs.1 h2 hi
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (radix_pos e)))
      (ih hs.2.2 h1 hh _)

theorem rhs_bound {a q : Nat} {E : List Nat}
    (hs : Slow a E) (hn : 2^a * period E ≤ q)
    {j : Nat} (hj : j ≤ q) (z : Nat) :
    rhs E j z ≤ E.length*(32*q) := by
  induction E generalizing a z with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    rw [Slow] at hs
    obtain ⟨h1,_,h3⟩ := rest_bound hn
    have hh : period E * (j/period E) ≤ q := Nat.le_trans (Nat.mul_div_le _ _) hj
    rw [rhs,List.length_cons,Nat.succ_mul,Nat.add_comm (E.length*(32*q))]
    exact Nat.add_le_add (digit_bound hs.2.1 h3 hh (rev_lt _ _) (Nat.mod_lt _ (radix_pos e)))
      (ih hs.2.2 h1 _)

theorem core_bound {a q : Nat} {E : List Nat}
    (hs : Slow a E) (hn : 2^a * period E ≤ q) (z : Nat) :
    core E z ≤ E.length*(16*q) := by
  induction E generalizing a z with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    rw [Slow] at hs
    obtain ⟨h1,h2,_⟩ := rest_bound hn
    have hh := Nat.le_trans (cap_bound hs.1) (Nat.mul_le_mul_left 16 h2)
    rw [core,List.length_cons,Nat.succ_mul,Nat.add_comm (E.length*(16*q))]
    exact Nat.add_le_add (Nat.le_trans (Nat.sub_le _ _) hh) (ih hs.2.2 h1 _)

end RangeMode.Patch
