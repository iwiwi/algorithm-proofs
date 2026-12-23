module

public import Diameter.Diagonal
public import Diameter.Voronoi

@[expose] public section

/-!
# The reference coloring

The reference is used in specifications only. The geometric query
inspects at most four scores at a time.
-/

namespace Diameter.Polygon

def Live (n : Nat) (s : Set) := Within n s ∧ ∃ i, s i

def three (a b c : Nat) : Set := fun i => i = a ∨ i = b ∨ i = c

def Consecutive (s : Set) (a b : Nat) :=
  s a ∧ s b ∧ ((a < b ∧ ∀ i, s i → i ≤ a ∨ b ≤ i) ∨
    (b < a ∧ ∀ i, s i → b ≤ i ∧ i ≤ a))

theorem minimum (n : Nat) (w : Nat → Int) (s : Set) (active : Live n s) :
    ∃ i, s i ∧ ∀ j, s j → i ≠ j → Ahead i j (w i) (w j) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i,hi⟩ := active.2
    exact (Nat.not_lt_zero _ (active.1 i hi)).elim
  | succ n ih =>
    by_cases other : ∃ j, s j ∧ j < n
    · obtain ⟨i,⟨hi,lt⟩,least⟩ := ih (fun i => s i ∧ i < n) ⟨fun _ h => h.2,other⟩
      by_cases better : s n ∧ w n < w i
      · refine ⟨n,better.1,fun j hj ne => ?_⟩
        have := active.1 j hj
        have := better.2
        by_cases e : i = j
        · subst j; exact .inl better.2
        have := least j ⟨hj,by omega⟩ e
        unfold Ahead at *
        omega
      refine ⟨i,hi,fun j hj ne => ?_⟩
      have := active.1 j hj
      by_cases e : j = n
      · subst j
        have : ¬w n < w i := fun x => better ⟨hj,x⟩
        unfold Ahead
        omega
      exact least j ⟨hj,by omega⟩ ne
    obtain ⟨i,hi⟩ := active.2
    have all (j) (hj : s j) : j = n := by
      have := active.1 j hj
      have : ¬j < n := fun x => other ⟨j,hj,x⟩
      omega
    exact ⟨i,hi,fun j hj ne => (ne ((all i hi).trans (all j hj).symm)).elim⟩

variable {V : Type} {n : Nat} {δ : V → V → Int} {site : Nat → V} {s t : Set}
  {x : V} {a b c d : Nat}

open scoped Classical in
noncomputable def shade (n : Nat) (δ : V → V → Int) (site : Nat → V) (s : Set) (x : V) :=
  if live : Live n s then (minimum n (fun i => δ (site i) x) s live).choose else 0

noncomputable def cells (δ : V → V → Int) (site : Nat → V) (live : Live n s) :
    Cells δ site s where
  color := shade n δ site s
  selected x := by
    rw [shade,dite_eq_left live]
    exact (minimum n (fun i => δ (site i) x) s live).choose_spec.1
  least x j hj ne := by
    rw [shade,dite_eq_left live] at ne ⊢
    exact (minimum n (fun i => δ (site i) x) s live).choose_spec.2 j hj ne

theorem restrict (S : Live n s) (T : Live n t) (sub : ∀ j, t j → s j)
    (keep : t (shade n δ site s x)) : shade n δ site t x = shade n δ site s x :=
  (cells δ site S).delete (cells δ site T) sub keep

theorem at_union (S : Live n s) (T : Live n t)
    (l : shade n δ site s x = a) (r : shade n δ site t x = a) :
    shade n δ site (union s t) x = a := by
  have goal : Live n (union s t) :=
    ⟨fun i h => h.elim (S.1 i) (T.1 i),⟨a,.inl (l ▸ (cells δ site S).selected x)⟩⟩
  apply (cells δ site goal).owns (.inl (l ▸ (cells δ site S).selected x))
  intro j hj ne
  exact hj.elim (fun h => (cells δ site S).beats l h ne)
    (fun h => (cells δ site T).beats r h ne)

theorem three_live (ab : a < b) (bc : b < c) (cn : c < n) :
    Live n (three a b c) :=
  ⟨by intro i h; unfold three at h; omega,⟨a,.inl rfl⟩⟩

theorem four_live (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < n) :
    Live n (four a b c d) :=
  ⟨by intro i h; unfold four at h; omega,⟨a,.inl rfl⟩⟩

def dye (a b k : Nat) : Tint :=
  if k = a then .a else if k = b then .b else .c

theorem dye_a : dye a b c = .a ↔ c = a := by unfold dye; split <;> simp_all <;> split <;> simp

theorem dye_b (ne : a ≠ b) : dye a b c = .b ↔ c = b := by
  unfold dye
  split
  · subst c; simp [ne]
  split <;> simp_all

theorem dye_c : dye a b c = .c ↔ c ≠ a ∧ c ≠ b := by
  unfold dye
  split
  · subst c; simp
  split <;> simp_all

end Diameter.Polygon
