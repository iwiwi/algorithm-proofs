module

public import Sorting.Live.Play

@[expose] public section

/-!
# Transporting one prescribed population into the growing chain
-/

namespace Sorting.Live
open Finset

noncomputable section

def Single (c : Params) (θ L B : ℝ) (H : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I = H →
    ∃ t : Tree (Test I) (I → Ticket),
    ∀ f : I → ℝ, Function.Injective f → (∀ i, 0 < f i ∧ f i < L) → Generic f t →
      ValidRound c θ L B (t.run (realAnswer f)) (t.depth (realAnswer f)) ∧
      ∀ i, let z := t.run (realAnswer f) i
           z.lo ≤ f i ∧ f i ≤ z.lo + z.len

variable {n H : ℕ} {s g : Finset (Fin n)} {P : Promise n} {a θ L B : ℝ} {c : Params}

theorem Single.simulate (h : Single c θ L B H) (hs : Known P s)
    (hg : Disjoint s g) (hc : g.card = H)
    (win : ∀ r, P r → ∀ i ∈ g, a ≤ (gap s i r : ℝ) ∧ (gap s i r : ℝ) < a + L) :
    Game answer P (fun r (o : ↥g → Ticket) d =>
      ValidRound c θ L B o d ∧
      ∀ i : ↥g, a+(o i).lo ≤ (gap s i r : ℝ) ∧
        (gap s i r : ℝ) < a+(o i).lo+(o i).len) := by
  obtain ⟨t,ht⟩ := h ↥g (by rw [Fintype.card_coe,hc])
  choose q hq using compile_test hs hg a
  refine ⟨t.compile q,fun r hr => ?_⟩
  have hv : Function.Injective (index g r) := fun _ _ e =>
    Subtype.ext (r.injective (Fin.ext e))
  have hm : ∀ i j, index g r i < index g r j → coord s g a r i ≤ coord s g a r j := by
    intro i j h
    have h' : r (i : Fin n) < r (j : Fin n) := h
    exact sub_le_sub (Nat.cast_le.mpr (gap_mono s h'.le)) (le_refl a)
  have hw : ∀ i, 0 ≤ coord s g a r i ∧ coord s g a r i < L := by
    intro i
    obtain ⟨h₁,h₂⟩ := win r hr i i.property
    unfold coord
    constructor <;> linarith
  obtain ⟨⟨hvalid,hcost⟩,hcoord⟩ := strict_to_ranked ht hv hm hw
  obtain ⟨he,hd⟩ := Tree.compile_spec q (answer r) _ (fun u => hq u r hr) t
  rw [he]
  refine ⟨⟨hvalid, (add_le_add_left (Nat.cast_le.mpr hd) _).trans hcost⟩, fun i => ?_⟩
  obtain ⟨hl,hu⟩ := hcoord i
  unfold coord at hl hu ⊢
  constructor <;> linarith

end
end Sorting.Live
