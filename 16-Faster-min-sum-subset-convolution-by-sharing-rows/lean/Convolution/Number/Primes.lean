module

public import Convolution.Sums

@[expose] public section
set_option autoImplicit false

/-!
## Elementary prime supply

The sieve will only need a lower bound of order N divided by the square
of its bit length. We prove it using finite differences of the integers
L/i for any common multiple L of the first N positive integers.
-/

namespace MSSC
variable {a b c d p q w : Nat}

/-- Primality tested by trial division. -/
def primeTest (p : Nat) : Bool :=
  decide (2 ≤ p) && ((List.range p).filter (fun d => decide (2 ≤ d) && decide (p%d = 0))).isEmpty

def Prime (p : Nat) : Prop := primeTest p

theorem prime_iff : Prime p ↔ 2 ≤ p ∧ ∀ d < p, 2 ≤ d → ¬ d ∣ p := by
  simp [Prime,primeTest,List.filter_eq_nil_iff,Nat.dvd_iff_mod_eq_zero]

theorem Prime.ge (h : Prime p) : 2 ≤ p := (prime_iff.mp h).1

theorem Prime.pos (h : Prime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.ge

theorem Prime.coprime (h : Prime p) (hn : ¬p ∣ a) : p.Coprime a := by
  have hp := h.pos
  have e := Nat.gcd_le_left a hp
  have hg := Nat.gcd_dvd_left p a
  have hne : p.gcd a ≠ p := fun e => hn (Nat.gcd_eq_left_iff_dvd.mp e)
  have hh : ¬2 ≤ p.gcd a := fun hh => (prime_iff.mp h).2 _ (by omega) hh hg
  rw [Nat.coprime_iff_gcd_eq_one]
  have h₁ := Nat.gcd_pos_of_pos_left a hp
  omega

theorem Prime.distinct (h : Prime p) (g : Prime q) (hne : p ≠ q) : p.Coprime q := by
  apply h.coprime
  intro hd
  have hq := Nat.le_of_dvd g.pos hd
  exact (prime_iff.mp g).2 p (by omega) h.ge hd

theorem Prime.dvd_of_mul (h : Prime p) (hn : ¬p ∣ a) (hd : p ∣ a*b) : p ∣ b :=
  (h.coprime hn).dvd_of_dvd_mul_left hd

theorem prime_factor (h : 2 ≤ a) : ∃ p, Prime p ∧ p ∣ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases e : Prime a
    · exact ⟨a,e,Nat.dvd_refl _⟩
    have hh : ∃ d < a, 2 ≤ d ∧ d ∣ a := by
      apply Classical.byContradiction
      intro hn
      exact e (prime_iff.mpr ⟨h,fun d lt ge div => hn ⟨d,lt,ge,div⟩⟩)
    obtain ⟨d,lt,ge,div⟩ := hh
    obtain ⟨p,hp,hd⟩ := ih d lt ge
    exact ⟨p,hp,Nat.dvd_trans hd div⟩

theorem factor_bound {l : List Nat} (h : l.Nodup) (hp : ∀ p ∈ l, Prime p)
    (hd : ∀ p ∈ l, p ∣ a) (ha : 0 < a) : 2^l.length ≤ a := by
  induction l generalizing a with
  | nil => simp; exact ha
  | cons p l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    have pp := hp p (by simp)
    obtain ⟨b,rfl⟩ := hd p (by simp)
    have lb : 0 < b := Nat.pos_of_mul_pos_left ha
    have hq (q) (hq : q ∈ l) : q ∣ b :=
      (((hp q (by simp [hq])).distinct pp (by rintro rfl; contradiction))).dvd_of_dvd_mul_left
        (hd q (by simp [hq]))
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul pp.ge (ih hl (fun _ hu => hp _ (by simp [hu])) hq lb)

def primes (N : Nat) := (List.range N).filter primeTest

@[simp] theorem mem_primes : p ∈ primes a ↔ p < a ∧ Prime p := by
  simp [primes, Prime]

theorem primes_nodup (a : Nat) : (primes a).Nodup := List.nodup_range.filter _

theorem prime_product {N : Nat} (hp : Prime p) (h : p < N) : p ∣ (primes N).prod := by
  have hm := mem_primes.mpr ⟨h,hp⟩
  obtain ⟨l,r,he⟩ := List.append_of_mem hm
  rw [he,List.prod_append,List.prod_cons]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right p _) _

theorem prod_pos {l : List Nat} (h : ∀ p ∈ l, Prime p) : 0 < l.prod := by
  induction l with
  | nil => decide
  | cons p l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h _ (by simp)).pos (ih fun _ he => h _ (by simp [he]))

theorem prod_below {l : List Nat} (h : ∀ v ∈ l, v ≤ a) : l.prod ≤ a^l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm p]
    exact Nat.mul_le_mul (ih fun _ he => h _ (by simp [he])) (h _ (by simp))

theorem common_multiple (a w N : Nat) (ha : 0 < a) (hw : a < 2^w) (h : a < N) :
    a ∣ (primes N).prod ^ w := by
  induction w generalizing a with
  | zero => simp at hw; omega
  | succ w ih =>
    by_cases h₁ : a = 1
    · simp [h₁]
    obtain ⟨p,hp,b,rfl⟩ := prime_factor (show 2 ≤ a by omega)
    have lb : 0 < b := Nat.pos_of_mul_pos_left ha
    have h₂ := Nat.le_mul_of_pos_right p lb
    have h₃ := Nat.le_mul_of_pos_left b hp.pos
    have h₄ := Nat.mul_le_mul_right b hp.ge
    rw [Nat.pow_succ] at hw ⊢
    rw [Nat.mul_comm _ (primes N).prod]
    exact Nat.mul_dvd_mul (prime_product hp (by omega)) (ih b lb (by omega) (by omega))

end MSSC
