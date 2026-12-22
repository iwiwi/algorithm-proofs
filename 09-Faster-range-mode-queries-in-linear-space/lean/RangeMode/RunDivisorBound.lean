module

public import RangeMode.RunDivisors

@[expose] public section

namespace RangeMode.Run
open Probe

def constant (k : Nat) := 2*k^k

theorem constant_pos {k : Nat} (h : 0 < k) : 0 < constant k :=
  Nat.mul_pos (by decide) (Nat.pow_pos h)

theorem small_factor {k p : Nat} (hk : 0 < k) (hp : 1 < p) (e : Nat) :
    (e+1)^k ≤ constant k * p^e := by
  apply Nat.le_trans (Linear.power_absorb (e+1) hk)
  rw [Nat.pow_succ,constant,Nat.mul_comm 2 (k^k),Nat.mul_assoc,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _))

theorem large_factor {k p : Nat} (hp : 2^k ≤ p) (e : Nat) : (e+1)^k ≤ p^e := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self : e < 2^e) k)
  rw [← Nat.pow_mul,Nat.mul_comm e,Nat.pow_mul]
  exact Nat.pow_le_pow_left hp _

theorem divisor_list {k n : Nat} (hk : 0 < k) (hn : 0 < n) (b : Nat)
    (hb : ∀ x, 1 < x → x ∣ n → b ≤ x) :
    ∃ xs : List Nat, (∀ d : Nat, d ∣ n → d ∈ xs) ∧
      xs.length^k ≤ constant k ^ (2^k-b) * n := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨[1],fun _ h => by simp [Nat.eq_one_of_dvd_one h],
        by simpa using! Nat.pow_pos (constant_pos hk) (n := 2^k-b)⟩
    obtain ⟨p,hp⟩ := least_factor (show 1 < n by omega)
    obtain ⟨e,r,hr,hnr⟩ := strip_all hp.1 n hn
    have ht : r ∣ n := ⟨p^e,by rw [hr,Nat.mul_comm]⟩
    have hlt : r < n := by
      have hh := hp.2.1
      have hm := Nat.le_of_dvd hn ht
      by_cases he : r = n
      · exact False.elim (hnr (he ▸ hh))
      · omega
    have hr' := Nat.pos_of_dvd_of_pos ht hn
    have he' : ∀ x : Nat, 1 < x → x ∣ r → p+1 ≤ x := by
      intro x hx hd
      have := hp.2.2 x hx (Nat.dvd_trans hd ht)
      by_cases he : p = x
      · exact False.elim (hnr (he ▸ hd))
      · omega
    obtain ⟨xs,hx,hy⟩ := ih r hlt hr' (p+1) he'
    refine ⟨extend p e xs,extend_covers hp hr hx,?_⟩
    rw [extend_length,Nat.mul_pow,hr]
    have hp' := hb p hp.1 hp.2.1
    by_cases hs : 2^k ≤ p
    · apply Nat.le_trans (Nat.mul_le_mul (large_factor hs e) hy)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (constant_pos hk) (by omega))
    · apply Nat.le_trans (Nat.mul_le_mul (small_factor hk hp.1 e) hy)
      rw [Nat.mul_mul_mul_comm,← Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (constant_pos hk) (by omega))

/-- An explicit O(n^(1/k)) bound on the length of a divisor list.
The constant depends only on k. -/
theorem divisors {k n : Nat} (hk : 0 < k) (hn : 0 < n) :
    ∃ xs : List Nat, (∀ d : Nat, d ∣ n → d ∈ xs) ∧
      xs.length^k ≤ constant k ^ (2^k) * n :=
  divisor_list hk hn 0 (fun _ _ _ => Nat.zero_le _)

end RangeMode.Run
