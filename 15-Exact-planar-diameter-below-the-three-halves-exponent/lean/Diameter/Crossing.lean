module

public import Diameter.Sweep

@[expose] public section

/-!
# A fixed order for all normalizing subblocks

Number the sites starting at the beginning of a block, with final index r.
The complement runs from r+1 up to n-1. A difference of two rows must
avoid alternating sides of each horizontal cut around the face.
-/

namespace Diameter

/-- The four inequalities use a single threshold. Equality is always
assigned to the lower side. Ordered indices may coincide. -/
def Nonalternating (d : Nat → Int) (n : Nat) : Prop :=
  ∀ a b c e, a ≤ b → b ≤ c → c ≤ e → e < n → ∀ t : Int,
    ¬ ((d a ≤ t ∧ t < d b ∧ d c ≤ t ∧ t < d e) ∨
       (t < d a ∧ d b ≤ t ∧ t < d c ∧ d e ≤ t))

/-- Difference between the normalizing values of two rows. -/
def Bracket (d : Nat → Int) (r : Nat) (s : Int) : Prop :=
  (∃ i, i ≤ r ∧ d i ≤ s) ∧ ∃ i, i ≤ r ∧ s ≤ d i

/-- A minimum attained within the designated block over the allowed sites. -/
def MinimumOn (v w : Nat → Int) (K : Nat → Prop) (g : Int) : Prop :=
  (∃ i, K i ∧ v i + w i = g) ∧ ∀ i, K i → g ≤ v i + w i

theorem minimum_brackets {v u w : Nat → Int} {K : Nat → Prop}
    {r : Nat} {g h : Int} (inside : ∀ i, K i → i ≤ r)
    (a : MinimumOn v w K g) (b : MinimumOn u w K h) :
    Bracket (fun i => v i - u i) r (g-h) := by
  obtain ⟨⟨i, hi, ei⟩, va⟩ := a
  obtain ⟨⟨j, hj, ej⟩, vb⟩ := b
  exact ⟨⟨i, inside i hi, by have := vb i hi; dsimp; omega⟩,
         ⟨j, inside j hj, by have := va j hj; dsimp; omega⟩⟩

/-- Descending endpoint increment, breaking ties by descending lexicographic
order on the complementary row normalized at the final endpoint. -/
def Before (d : Nat → Int) (r n : Nat) : Prop :=
  d 0 ≤ d r ∧ (d 0 = d r → ∀ j, r < j → j < n → d j < d r →
    ∃ p, r < p ∧ p < j ∧ d r < d p)

/-- A strict win by the later row rules out any subsequent strict loss.
The same order works for every shift bracketed inside the block. -/
theorem ordered_crossing {d : Nat → Int} {r n j k : Nat} {s : Int}
    (na : Nonalternating d n) (ord : Before d r n) (br : Bracket d r s)
    (rj : r < j) (jk : j < k) (kn : k < n) (lose : d j < s) : d k ≤ s := by
  by_cases win : s < d k
  · obtain ⟨⟨l, hl, el⟩, h, hh, eh⟩ := br
    have left : s ≤ d 0 := by
      apply Classical.byContradiction; intro h0
      exact na 0 h j k (Nat.zero_le _) (by omega) (by omega) kn (s-1)
        (.inl ⟨by omega, by omega, by omega, by omega⟩)
    have right : d r ≤ s := by
      apply Classical.byContradiction; intro h0
      exact na l r j k hl (by omega) (by omega) kn s (.inl ⟨el,by omega,by omega,win⟩)
    have := ord.1
    obtain ⟨p, hp, pj, ep⟩ := ord.2 (by omega) j rj (by omega) (by omega)
    exact (na r p j k (by omega) (by omega) (by omega) kn s
      (.inl ⟨right,by omega,by omega,win⟩)).elim
  · omega

/-- Rows have arbitrary integer shifts. -/
def RowTest (v : Nat → Nat → Int) (g w : Nat → Int) (j i : Nat) : Bool :=
  decide (g i ≤ v i j + w j)

/-- The Boolean implication needed by the scan follows from the continuous
comparison, for any comparison weights. A strict test subtracts one unit
from the corresponding integer weight. -/
theorem rowTest_cross {v : Nat → Nat → Int} {r n j k : Nat} {g w : Nat → Int}
    (geom : ∀ x y, x < y →
       let d := fun i => v x i - v y i
       Nonalternating d n ∧ Before d r n ∧ Bracket d r (g x - g y))
    (rj : r < j) (jk : j < k) (kn : k < n) :
    Cross (RowTest v g w j) (RowTest v g w k) := by
  intro x y xy a b c
  obtain ⟨na, ord, br⟩ := geom x y xy
  simp only [RowTest, decide_eq_true_eq, decide_eq_false_iff_not] at a b c ⊢
  have := ordered_crossing na ord br rj jk kn (by omega)
  omega

/-- Later rows win suffix-lexicographic ties. -/
def LaterWins (d : Nat → Int) (n : Nat) (s : Int) (j : Nat) : Prop :=
  ∀ k, j ≤ k → k < n → s < d k → ∃ t, j ≤ t ∧ t < k ∧ d t < s

theorem laterWins_mono {d : Nat → Int} {r n j l : Nat} {s : Int}
    (na : Nonalternating d n) (ord : Before d r n) (br : Bracket d r s)
    (rj : r < j) (jl : j ≤ l) (hj : LaterWins d n s j) : LaterWins d n s l := by
  intro k lk kn hk
  obtain ⟨t,jt,tk,ht⟩ := hj k (by omega) kn hk
  have := ordered_crossing na ord br (by omega : r < t) tk kn ht
  omega

/-- Any suffix-lexicographic winner also wins the primary comparison. -/
theorem laterWins_weak {d : Nat → Int} {n j : Nat} {s : Int}
    (jn : j < n) (hj : LaterWins d n s j) : d j ≤ s := by
  apply Classical.byContradiction; intro h; have h : s < d j := by omega
  obtain ⟨t,_,_,_⟩ := hj j (Nat.le_refl _) jn h
  omega

end Diameter
