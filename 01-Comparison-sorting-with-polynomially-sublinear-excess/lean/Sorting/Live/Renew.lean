module

public import Sorting.Live.Update

@[expose] public section

/-!
# Accounting for a group of new outputs
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

variable {o : Fin n → q.Result} {d : ℕ}

theorem in_group (f : q.Map n) (hg : x ∈ g) : replace g f (out o) x = (o x).1 := by
  simp only [replace,ite_eq_left hg,out]

theorem not_in_group (f : q.Map n) (hg : x ∉ g) : replace g f (out o) x = f x := by
  simp only [replace,ite_eq_right hg]

theorem downward {p : ℕ} {s : q.Result} {i : q.Level}
    (h : Good j p s) (he : s.1.level = some i) : i < j := by
  obtain ⟨s,k⟩ := s
  cases s with
  | ready => contradiction
  | wait l a e =>
    simp only [Slot.level] at he
    split at he
    next => cases he;exact h.1
    next => contradiction

theorem old_or_ready (hd : due u f = ∅) (hc : g.card = q.H) :
    (due u (replace g f (out o))).card ≤ q.H := by
  apply le_trans _ hc.le
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  by_contra hg
  rw [not_in_group _ hg] at he
  exact empty_due hd hx he

theorem keep (hd : due u f = ∅) (hs : Sound P r u f) (hm : u.card ≤ q.m)
    (hc : g.card = q.H)
    (hQ : ∀ ρ, Q ρ → P ρ)
    (hw : ∀ ρ, Q ρ → ∀ x ∈ g, Good j (gap r x ρ) (o x)) (hp : ∃ ρ, Q ρ) :
    Sound Q r u (replace g f (out o)) := by
  intro x hx
  by_cases he : x ∈ g
  · rw [in_group _ he]
    have hh := fun ρ hρ => hw ρ hρ x he
    obtain ⟨ρ,hρ⟩ := hp
    obtain ⟨s,b,he⟩ : ∃ s b, o x = (s,b) := ⟨_,_,rfl⟩
    cases s with
    | ready k =>
      rw [he,Cert]
      refine ⟨b,fun ρ hρ => ?_⟩
      have hu := hh ρ hρ
      rw [he,Good] at hu
      exact ⟨hu.1,le_trans (Nat.add_le_add_left (old_or_ready hd hc) _) hu.2⟩
    | wait i a e =>
      have hu := hh ρ hρ
      rw [he,Good] at hu
      rw [he,Cert,hu.2.2.1]
      refine ⟨hu.2.1,le_rfl,by simpa using (Nat.cast_le (α := ℝ)).mpr hm,?_⟩
      intro ρ hρ
      have hv := hh ρ hρ
      rw [he,Good] at hv
      rw [add_zero]
      exact hv.2.2.2
  rw [not_in_group _ he]
  have hb := hs x hx
  have hh := empty_due hd hx
  cases hv : f x with
  | ready => rw [hv] at hh;exact False.elim (hh trivial)
  | wait i a e =>
    rw [hv,Cert] at hb
    exact ⟨hb.1,hb.2.1,hb.2.2.1,fun ρ hρ => hb.2.2.2 ρ (hQ ρ hρ)⟩

theorem refresh (hg : g ⊆ u) {b : ℝ} (hp : (g.card:ℝ)*b ≤ Φ g f)
    (hy : (d:ℝ) + Φ g (out o) ≤ g.card*b - 1/q.t) :
    (d:ℝ) + Φ u (replace g f (out o)) ≤ Φ u f - 1/q.t := by
  have he : ∑ x ∈ u \ g, q.fee (replace g f (out o) x) = ∑ x ∈ u \ g, q.fee (f x) := by
    exact sum_congr rfl (fun x hx => by rw [not_in_group _ (mem_sdiff.mp hx).2])
  have he' : ∑ x ∈ g, q.fee (replace g f (out o) x) = Φ g (out o) :=
    sum_congr rfl (fun x hx => by rw [in_group _ hx];rfl)
  unfold Φ at hp hy he' ⊢
  rw [←sum_sdiff hg,←sum_sdiff (f := fun x => q.fee (f x)) hg,he,he']
  linarith only [hp,hy]

end
end Sorting.Live.Board
