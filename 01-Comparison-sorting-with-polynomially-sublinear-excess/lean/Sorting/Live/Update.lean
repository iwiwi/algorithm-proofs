module

public import Sorting.Live.End
public import Sorting.Live.Advance
public import Sorting.Game

@[expose] public section

/-!
# Applying the smallest level first
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

abbrev Result (q : Board) := q.Slot × ℕ

def out (o : Fin n → q.Result) : q.Map n := fun x => (o x).1

def Good (j : q.Level) (p : ℕ) : q.Result → Prop
  | (.wait i a e,_) => i < j ∧ 0 ≤ a ∧ e = 0 ∧ a ≤ (p:ℝ) ∧ (p:ℝ) < a + q.D i
  | (.ready k,a) => a ≤ p ∧ p + q.H ≤ a+2^k

def Input (r g : Finset (Fin n)) (a : ℝ) (j : q.Level) (ρ : Rank n) :=
  ∀ x ∈ g, a ≤ (gap r x ρ:ℝ) ∧ (gap r x ρ:ℝ) < a + q.L j

def Output (r g : Finset (Fin n)) (j : q.Level) (ρ : Rank n) (o : Fin n → q.Result) (d : ℕ) :=
  (∀ x ∈ g, Good j (gap r x ρ) (o x)) ∧
  (d:ℝ) + Φ g (out o) ≤ g.card * q.price j - 1/q.t

def Play (q : Board) :=
  ∀ {n : ℕ} {P : Promise n} {r g : Finset (Fin n)} {a : ℝ} {j : q.Level},
  Known P r → Disjoint r g → g.card = q.H → 0 ≤ a → (∀ ρ, P ρ → Input r g a j ρ) →
  Game answer P (Output r g j)

def replace (g : Finset (Fin n)) (f f' : q.Map n) : q.Map n :=
  fun x => if x ∈ g then f' x else f x

variable {f' : q.Map n}

theorem crowded (hc : g.card = q.H) (hs : ∀ i < j, Stable u f i)
    (h : Packed u f) (hdown : ∀ x ∈ g, ∀ i, (f' x).level = some i → i < j) :
    Packed u (replace g f f') := by
  rintro i v hv ⟨b,hb⟩
  have hk : Block (v \ g) f i := by
    refine ⟨b,fun x hx => ?_⟩
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    simpa only [replace,ite_eq_right hx'] using hb x hx
  rcases eq_empty_or_nonempty (v ∩ g) with he|he
  · have he' : v \ g = v := sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr he)
    rw [he'] at hk
    exact h i v hv hk
  obtain ⟨x,hx⟩ := he
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have ht : (f' x).level = some i := by
    simpa only [replace,ite_eq_left hx'] using (hb x hx).1
  have ha := hs i (hdown x hx' i ht) _ ((sdiff_subset.trans hv)) hk
  have hz := card_sdiff_add_card_inter v g
  have hw := card_le_card (inter_subset_right (s₁ := v) (s₂ := g))
  apply le_trans _ (q.room i)
  exact_mod_cast (show v.card ≤ 2*q.H by omega)

theorem group_input (hs : Sound P r u f) (hg : g ⊆ u) (hc : g.card = q.H)
    (h : Block g f j) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ ρ, P ρ → Input r g a j ρ) ∧
        (g.card:ℝ)*q.price j ≤ Φ g f := by
  have hp : g.Nonempty := card_pos.mp (hc.symm ▸ q.hp)
  obtain ⟨x,hx,hmin⟩ := exists_min_image g (fun z => (f z).look) hp
  obtain ⟨b,hb⟩ := h
  have he (z) (hz : z ∈ g) :
      0 ≤ (f z).look ∧
      (∀ ρ, P ρ → (f z).look ≤ (gap r z ρ:ℝ) ∧
        (gap r z ρ:ℝ) < (f z).look + q.D j + q.W j) ∧
      q.price j ≤ q.fee (f z) := by
    have hc' := hs z (hg hz)
    obtain ⟨e,hl,he⟩ := Slot.unpack (hb z hz).1
    rw [he,Cert] at hc'
    refine ⟨hc'.1,fun ρ hρ => ⟨(hc'.2.2.2 ρ hρ).1,
        (hc'.2.2.2 ρ hρ).2.trans (by linarith only [hl])⟩,?_⟩
    rw [he,fee]
    exact le_add_of_nonneg_right (extra_nn _ hc'.2.1)
  refine ⟨_,(he x hx).1,?_,?_⟩
  · intro ρ hρ y hy
    have hs' := (he y hy).2.1 ρ hρ
    refine ⟨(hmin y hy).trans hs'.1,?_⟩
    unfold L
    linarith only [(hb x hx).2.1,(hb y hy).2.2,hs'.2]
  · simpa only [Φ,sum_const,nsmul_eq_mul] using
      sum_le_sum (s := g) (fun z hz => (he z hz).2.2)

end
end Sorting.Live.Board
