module

public import Sorting.Live.Split

@[expose] public section

/-!
# Compiling the local searches to legal group moves
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

theorem combine (F : Fin n → ℝ)
    (h : ∀ x ∈ g, Game answer P (fun ρ (y : q.Result) d =>
      Good j (gap r x ρ) y ∧ (d:ℝ)+q.fee y.1 ≤ F x)) :
    Game answer P (fun ρ (o : Fin n → q.Result) d =>
      (∀ x ∈ g, Good j (gap r x ρ) (o x)) ∧ (d:ℝ) + Φ g (out o) ≤ ∑ x ∈ g, F x) := by
  induction g using Finset.induction_on with
  | empty =>
    exact Game.done (fun _ => (.ready 0,0)) (fun _ _ => by simp [Φ])
  | @insert x g hx ih =>
    have ht := ih (fun y hy => h y (mem_insert_of_mem hy))
    apply (h x (mem_insert_self _ _)).bind
    intro w d
    let P' : Promise n := fun ρ => P ρ ∧
      Good j (gap r x ρ) w ∧ (d:ℝ)+q.fee w.1 ≤ F x
    have hu := ht.mono (P' := P') (fun _ h => h.1) (fun _ _ _ _ z => z)
    apply hu.ret (fun o _ => Function.update o x w)
    intro ρ hρ o k ho
    constructor
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa only [Function.update_self] using hρ.2.1
      · have hn : y ≠ x := fun he => hx (he ▸ hy)
        rw [Function.update_of_ne hn]
        exact ho.1 y hy
    have he : Φ g (out (Function.update o x w)) = Φ g (out o) := by
      apply sum_congr rfl
      intro y hy
      have hn : y ≠ x := fun he => hx (he ▸ hy)
      simp only [out,Function.update_of_ne hn]
    have hv : Φ (insert x g) (out (Function.update o x w)) = q.fee w.1 + Φ g (out o) := by
      rw [←he,Φ,sum_insert hx,Φ]
      simp only [out,Function.update_self]
    rw [hv,sum_insert hx,Nat.cast_add]
    linarith only [hρ.2.2,ho.2]

namespace Terms
variable (s : Terms q j)

theorem budget : lg (q.L j) + s.B - s.c.gain*(s.c.rate*s.B) + s.overhead
    ≤ q.price j - 1/q.t := by
  have he : 9/(q.t:ℝ) = 4/q.t+4/q.t+1/q.t := by ring
  rw [s.price,overhead]
  linarith only [s.debt,he,q.prep j]

include s in
theorem play (hr : Known P r) (hg : Disjoint r g) (hc : g.card = q.H)
    (ha : 0 ≤ a) (h : ∀ ρ, P ρ → Input r g a j ρ) :
    Game answer P (Output r g j) := by
  apply (s.solve hr hg hc h).bind
  intro o d
  let Q : Promise n := fun ρ => P ρ ∧ ValidRound s.c s.θ (q.L j) s.B o d ∧
    ∀ i : ↥g, a+(o i).lo ≤ (gap r i ρ:ℝ) ∧
      (gap r i ρ:ℝ) < a + (o i).lo + (o i).len
  by_cases hp : ∃ ρ, Q ρ
  case neg => exact Game.done (fun _ => (.ready 0,0)) (fun ρ hρ => (hp ⟨ρ,hρ⟩).elim)
  obtain ⟨ρ,hρ⟩ := hp
  let F := fun x => if hx : x ∈ g then
    (o ⟨x,hx⟩).charge (q.L j) s.B s.θ + s.overhead else 0
  have hQ := hr.weaken (Q := Q) (fun _ z => z.1)
  have hb : ∀ x ∈ g, Game answer Q (fun ρ (y : q.Result) d =>
      Good j (gap r x ρ) y ∧ (d:ℝ)+q.fee y.1 ≤ F x) := by
    intro x hx
    have hv := hρ.2.1.1 ⟨x,hx⟩
    simp only [F,dite_eq_left hx]
    exact s.split_ticket hQ (fun h => disjoint_left.mp hg h hx)
      (add_nonneg ha hv.1) hv (fun _ z => z.2.2 ⟨x,hx⟩)
  apply (combine F hb).mono (fun _ h => h)
  intro ρ' _ w k hw
  refine ⟨hw.1,?_⟩
  have he : ∑ x ∈ g, F x =
      (∑ i : ↥g, (o i).charge (q.L j) s.B s.θ) + g.card*s.overhead := by
    rw [←sum_coe_sort g F]
    simp only [F,dite_eq_left (Subtype.property _),sum_add_distrib,sum_const,card_univ,
      Fintype.card_coe,nsmul_eq_mul]
  have hd := hρ.2.1.2
  rw [Fintype.card_coe] at hd
  have hh := Nat.cast_nonneg (α := ℝ) g.card
  have hp : 1 ≤ (g.card:ℝ) := Nat.one_le_cast.mpr (hc.symm ▸ q.hp)
  rw [Nat.cast_add]
  linarith only [hd,he,hw.2,mul_le_mul_of_nonneg_left s.budget hh,
    le_mul_of_one_le_left (one_div_pos.mpr q.pos).le hp]
end Terms

theorem play (hc : ∀ i, Nonempty (q.Terms i)) : q.Play := by
  intro n P r g a j hr hg h ha hw
  obtain ⟨s⟩ := hc j
  exact s.play hr hg h ha hw

end
end Sorting.Live.Board
