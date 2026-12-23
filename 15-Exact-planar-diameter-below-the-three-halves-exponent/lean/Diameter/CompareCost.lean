module

public import Diameter.CompareOrder

@[expose] public section

/-!
# Encoding an integral threshold by a unique tight comparison arc
-/

namespace Diameter.Probe

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {P W : Nat}
  {w : D → Int} {t : Int} {s : V} {d : D} {q : V → Int}

def base (W : Nat) : Int := 2*(W : Int)+2

def price (w : D → Int) (P W : Nat) (t : Int) : Dart D → Int
  | .old d => 2*w d
  | .toX _ => base W
  | .toY _ => base W+1+2*t
  | .fromX _ | .fromY _ => 2*(P : Int)+1

def potential (A : Layout V D) (q : V → Int) (W : Nat) (t : Int) : Node V D → Int
  | .inl x => 2*q x
  | .inr d => min (2*q (A.vertex d)+base W) (2*q (A.End d)+base W+1+2*t)

theorem nonneg (lo : ∀ d, 0 ≤ w d) (u : -(W : Int) ≤ t) (e : Dart D) :
    0 ≤ price w P W t e := by
  cases e with
  | old d => have := lo d;rw [price];omega
  | _ => simp only [price,base] <;> omega

variable (δ : ∀ x, Shortest (network A w) s x (q x))
include δ

theorem upper (d : D) : q (A.vertex d) ≤ q (A.End d)+w d :=
  (δ _).2 _ ((δ _).1.append (.one ⟨d,rfl,rfl,rfl⟩))

theorem lower (ok : A.Valid face) (hi : ∀ d, w d ≤ (P : Int))
    (u : -(W : Int) ≤ t) (e : Dart D) :
    potential A q W t ((map A).vertex e) ≤
      potential A q W t ((map A).End e) + price w P W t e := by
  cases e with
  | old d =>
    have := upper δ d
    change 2*q (A.vertex d) ≤ 2*q (A.End d)+2*w d
    omega
  | toX d =>
    change potential A q W t (.inr d) ≤ 2*q (A.vertex d)+base W
    exact Int.min_le_left _ _
  | toY d =>
    change potential A q W t (.inr d) ≤ 2*q (A.End d)+(base W+1+2*t)
    rw [potential];omega
  | fromX d =>
    have := upper δ d
    have := hi d
    change 2*q (A.vertex d) ≤ potential A q W t (.inr d)+(2*(P : Int)+1)
    rw [potential];unfold base;omega
  | fromY d =>
    have e := upper δ (A.rev d)
    rw [Layout.End,ok.dual] at e
    have := hi (A.rev d)
    change 2*q (A.End d) ≤ potential A q W t (.inr d)+(2*(P : Int)+1)
    change q (A.End d) ≤ _ at e
    rw [potential];unfold base;omega

omit δ in
theorem lifted {x : V} {a : Int} (z : Walk (network A w) s x a) :
    Walk (network (map A) (price w P W t)) (.inl s) (.inl x) (2*a) := by
  induction z with
  | nil => exact .nil _
  | step e _ ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    rw [Int.mul_add]
    exact .step ⟨.old d,rfl,rfl,rfl⟩ ih

theorem reach (x : Node V D) :
    Walk (network (map A) (price w P W t)) (.inl s) x (potential A q W t x) := by
  rcases x with y|d
  · exact lifted (δ _).1
  rw [potential]
  by_cases h : 2*q (A.vertex d)+base W ≤ 2*q (A.End d)+base W+1+2*t
  · rw [Int.min_eq_left h]
    exact (lifted (δ _).1).append (.one ⟨.toX d,rfl,rfl,rfl⟩)
  rw [Int.min_eq_right (by omega),show 2*q (A.End d)+base W+1+2*t =
    2*q (A.End d)+(base W+1+2*t) by omega]
  exact (lifted (δ _).1).append (.one ⟨.toY d,rfl,rfl,rfl⟩)

theorem optimal (ok : A.Valid face) (hi : ∀ d, w d ≤ (P : Int))
    (u : -(W : Int) ≤ t) (x : Node V D) :
    Shortest (network (map A) (price w P W t)) (.inl s) x (potential A q W t x) := by
  refine ⟨reach δ _,?_⟩
  have z : q s ≤ 0 := (δ s).2 _ (.nil _)
  intro a p
  have triangle {x y b} (wlk : Walk (network (map A) (price w P W t)) x y b) :
      potential A q W t y ≤ potential A q W t x + b := by
    induction wlk with
    | nil => simp
    | step e _ ih =>
      obtain ⟨d,rfl,rfl,rfl⟩ := e
      have := lower δ ok hi u d
      omega
  have := triangle p
  rw [potential] at this
  omega

end Diameter.Probe
