module

public import RangeMode.Rounding
public import RangeMode.Totals

@[expose] public section

/-! Elementary divisor bound over the Lean standard library. We exhibit
a covering list instead of depending on a factorization library. -/
namespace RangeMode.Run
open Probe

def Least (p n : Nat) : Prop := 1 < p ∧ p ∣ n ∧ ∀ x, 1 < x → x ∣ n → p ≤ x

theorem least_factor {n : Nat} (h : 1 < n) : ∃ p, Least p n := by
  suffices ∀ x, 1 < x → x ∣ n → ∃ p, Least p n from this n h (Nat.dvd_refl _)
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx hd
    by_cases hh : ∀ y, 1 < y → y ∣ n → x ≤ y
    · exact ⟨x,hx,hd,hh⟩
    · simp only [Classical.not_forall] at hh
      obtain ⟨y,hy,he,hl⟩ := hh
      exact ih y (by omega) hy he

theorem prime_like {p n : Nat} (h : Least p n) {d : Nat} (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have h0 := h.1
  have h1 := Nat.le_of_dvd (show 0 < p by omega) hd
  have h2 := Nat.pos_of_dvd_of_pos hd (show 0 < p by omega)
  by_cases he : d = 1
  · exact Or.inl he
  · have := h.2.2 d (by omega) (Nat.dvd_trans hd h.2.1)
    omega

theorem power_divisor {p n : Nat} (h : Least p n) {e d : Nat}
    (hd : d ∣ p^e) : ∃ i ≤ e, p^i = d := by
  induction e generalizing d with
  | zero =>
    have he : d = 1 := Nat.eq_one_of_dvd_one hd
    exact ⟨0,by omega,by simp [he]⟩
  | succ e ih =>
    rw [Nat.pow_succ,Nat.dvd_mul] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := hd
    obtain ⟨i,hi,rfl⟩ := ih ha
    rcases prime_like h hb with rfl|rfl
    · exact ⟨i,by omega,by simp⟩
    · exact ⟨i+1,by omega,Nat.pow_succ _ _⟩

theorem strip_all {p : Nat} (hp : 1 < p) (n : Nat) (hn : 0 < n) :
    ∃ e r, n = p^e*r ∧ ¬p ∣ r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨s,hs⟩ := hd
      have hs' : 0 < s := Nat.pos_of_mul_pos_left (hs ▸ hn : 0 < p*s)
      have hl := Nat.mul_lt_mul_of_pos_right hp hs'
      obtain ⟨e,r,he,hr⟩ := ih s (by omega) hs'
      exact ⟨e+1,r,by rw [hs,he,Nat.pow_succ',Nat.mul_assoc],hr⟩
    · exact ⟨0,n,by simp,hd⟩

def extend (p e : Nat) (xs : List Nat) :=
  (List.range (e+1)).flatMap (fun i => xs.map (p^i * ·))

theorem extend_length (p e : Nat) (xs : List Nat) :
    (extend p e xs).length = (e+1)*xs.length := by
  suffices ∀ ys : List Nat,
      (ys.flatMap (fun i => xs.map (p^i * ·))).length = ys.length*xs.length by
    simpa [extend] using this (List.range (e+1))
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem extend_covers {n p e r : Nat} {xs : List Nat} (hp : Least p n)
    (hr : n = p^e*r) (h : ∀ d : Nat, d ∣ r → d ∈ xs) :
    ∀ d : Nat, d ∣ n → d ∈ extend p e xs := by
  intro d hd
  rw [hr,Nat.dvd_mul] at hd
  obtain ⟨a,b,ha,hb,rfl⟩ := hd
  obtain ⟨i,hi,rfl⟩ := power_divisor hp ha
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b,h b hb,rfl⟩⟩

end RangeMode.Run
