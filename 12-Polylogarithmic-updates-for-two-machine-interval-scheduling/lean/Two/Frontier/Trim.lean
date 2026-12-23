module
public import Two.Frontier.Column

@[expose] public section
namespace Two.Agenda

def highest (x : Sizes) : Nat → Nat
  | 0 => 0
  | n+1 => if x (n+1) = 0 then highest x n else n+1

def used (d : Agenda) (x : Sizes) := highest x d.len

variable {d e : Agenda} {x : Sizes} {H n k i a : Nat}

theorem last_le (x : Sizes) (n : Nat) : highest x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [highest]; split <;> omega

theorem last_high (x : Sizes) (n : Nat) :
    highest x n = 0 ∨ 0 < x (highest x n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih => rw [highest]; split; exact ih; omega

theorem nonzero_before (q : i ≤ n) (h : 0 < x i) : i ≤ highest x n := by
  induction n with
  | zero => exact q
  | succ n ih =>
    rw [highest]
    split
    next z => apply ih; by_cases e : i=n+1; rw [e,z] at h; all_goals omega
    exact q

theorem used_le (d : Agenda) (x : Sizes) : d.used x ≤ d.len := last_le ..

theorem used_zero (d : Agenda) : d.used (fun _ => 0) = 0 := by
  rcases last_high (fun _ => 0) d.len with h|h
  · exact h
  exact False.elim (Nat.lt_irrefl _ h)

theorem used_empty (a : d.used x ≤ i) (z : i < k) (q : k ≤ d.len) :
    x k = 0 := Nat.eq_zero_of_not_pos (fun r =>
      Nat.not_lt_of_le (Nat.le_trans (nonzero_before q r) a) z)

theorem after_empty (a : d.used x ≤ i) : d.after x i = 0 :=
  (portion_eq (g:=fun _ => 0) (fun _ q h => used_empty a q h)).trans (portion_zero ..)

theorem age_empty (a : d.used x ≤ i) : d.age x i = 0 := by
  have q (j : Nat) (s : i < j) (t : j ≤ d.len) : d.load x j = 0 := by
    rw [load,used_empty a s t,Nat.mul_zero]
  exact (portion_eq (g:=fun _ => 0) q).trans (portion_zero ..)

theorem span_empty (a : d.used x < i) (u : i ≤ d.len) : d.span x i = 0 := by
  rw [span,used_empty (Nat.le_refl _) a u,after_empty (Nat.le_of_lt a)]

theorem billable (d : Agenda) (x : Sizes) (k a : Nat) :
    d.arrive x k a=0 ↔ a=0 ∧ d.used x ≤ k := by
  unfold arrive
  refine ⟨fun z => ⟨by omega,?_⟩,fun h => by rw [after_empty h.2,h.1]⟩
  by_cases v : d.used x ≤ k
  · exact v
  have h := portion_mem x (Nat.lt_of_not_ge v) (d.used_le x)
  have b : d.used x = 0 ∨ 0<x (d.used x) := last_high ..
  unfold after at z
  omega

theorem Next.count (v : Next H d e k) (x : Sizes) (a : Nat) :
    e.used (d.renew x k a)=if d.arrive x k a=0 then d.used x else e.len := by
  rw [used,v.len,highest,renew_end]
  split
  next z =>
    have f : highest (d.renew x k a) k = highest x k := by
      suffices ∀ i, i≤k → highest (d.renew x k a) i=highest x i from this _ (Nat.le_refl _)
      intro i r
      induction i with
      | zero => rfl
      | succ i ih => rw [highest,highest,renew_at _ _ _ r,ih (by omega)]
    rw [f]
    have b := ((billable ..).mp z).2
    apply Nat.le_antisymm
    · rcases last_high x k with u|u
      · rw [u]; exact Nat.zero_le _
      exact nonzero_before (Nat.le_trans (last_le ..) v.stop) u
    rcases last_high x d.len with u|u
    · exact Nat.le_trans (Nat.le_of_eq u) (Nat.zero_le _)
    exact nonzero_before b u
  rfl

end Two.Agenda
