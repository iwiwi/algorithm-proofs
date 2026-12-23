module

public import Diameter.Crossing
public import Diameter.Walk
public import Diameter.Rotation.QAlternation

@[expose] public section

/-!
# Relative distances on one face of a sphere map

The distances are directed and finite. The comparison threshold may be
negative. Ties on its lower side need no perturbation.
-/

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f m r : Nat} {G : Graph V} {δ : V → V → Int}

def Realizes (G : Graph V) (δ : V → V → Int) := ∀ a b, Shortest G a b (δ a b)

def Drawn (G : Graph V) (A : Layout V D) :=
  ∀ x y w, G x y w → ∃ d, A.vertex d = x ∧ A.End d = y

theorem Realizes.edge (dist : Realizes G δ) {a b w} (e : G a b w) (x) :
    δ a x ≤ w + δ b x :=
  (dist a x).2 _ (.step e (dist b x).1)

theorem Realizes.tight_tail (dist : Realizes G δ) {a b c w t}
    (e : G a b w) (p : Walk G b c t) (eq : w + t = δ a c) :
    t = δ b c := by
  have := dist.edge e c
  have := (dist b c).2 _ p
  omega

/-- A region closed along tight edges to one destination is connected. -/
theorem Realizes.connected (dist : Realizes G δ) (dr : Drawn G A)
    (x : V) (P : V → Prop)
    (closed : ∀ a b w, G a b w → δ a x = w + δ b x → P a → P b) :
    A.Connected P := by
  intro Q inside a b ha hb
  have chain {u v t} (walk : Walk G u v t) (ev : v = x) (et : t = δ u x) (hu : P u) :
      Q u = Q v := by
    induction walk with
    | nil => rfl
    | @step u v z w c e p ih =>
      subst z
      have tail := dist.tight_tail e p et
      have hv := closed u v w e (by omega) hu
      obtain ⟨d, hd, de⟩ := dr _ _ _ e
      have q : Q u = Q v := by
        rw [←hd, ←de]
        exact inside d (hd.symm ▸ hu) (de.symm ▸ hv)
      exact q.trans (ih rfl tail hv)
  exact (chain (dist a x).1 rfl rfl ha).trans (chain (dist b x).1 rfl rfl hb).symm

theorem relative_connected (dist : Realizes G δ) (dr : Drawn G A)
    (x y : V) (t : Int) :
    A.Connected (fun a => δ a x - δ a y ≤ t) ∧
    A.Connected (fun a => ¬δ a x - δ a y ≤ t) := by
  constructor
  · apply dist.connected dr x
    intro a b w e tight ha
    have := dist.edge e y
    omega
  · apply dist.connected dr y
    intro a b w e tight ha
    have := dist.edge e x
    omega

theorem of_no_four {d : Nat → Int}
    (h : ∀ t, Planar.Reporting.NoFour (fun i => d i ≤ t) m) :
    Nonalternating d m := by
  intro a b c e ab bc ce em t bad
  have nab : a < b := by
    by_cases eq : a = b
    · subst a; omega
    · omega
  have nbc : b < c := by
    by_cases eq : b = c
    · subst b; omega
    · omega
  have nce : c < e := by
    by_cases eq : c = e
    · subst c; omega
    · omega
  apply h t a b c e nab nbc nce em
  omega

theorem facial (sphere : A.Sphere face n h f)
    (dist : Realizes G δ) (dr : Drawn G A) (L : A.Listing face m) (x y : V) :
    Nonalternating (fun i => δ (L.point i) x - δ (L.point i) y) m := by
  apply of_no_four
  intro t
  obtain ⟨left,right⟩ := relative_connected dist dr x y t
  exact L.no_four sphere left right

/-- The grouped threshold primitive for actual cofacial directed distances. -/
theorem facial_tests (sphere : A.Sphere face n h f) (dist : Realizes G δ)
    (dr : Drawn G A) (L : A.Listing face m) (x : Nat → V)
    (w g q : Nat → Int) (K : Nat → Prop) (inside : ∀ i, K i → i ≤ r)
    (minimum : ∀ a, MinimumOn (fun i => δ (L.point i) (x a)) w K (g a))
    (sorted : ∀ a b, a < b →
      Before (fun i => δ (L.point i) (x a) - δ (L.point i) (x b)) r m)
    {j k : Nat} (rj : r < j) (jk : j < k) (km : k < m) :
    let p := RowTest (fun a i => δ (L.point i) (x a)) g q
    Cross (p j) (p k) := by
  apply rowTest_cross _ rj jk km
  intro a b ab
  exact ⟨facial sphere dist dr L _ _, sorted _ _ ab,
    minimum_brackets inside (minimum _) (minimum _)⟩

end Diameter
