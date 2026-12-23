module

public import Diameter.Price.Projection

@[expose] public section

/-!
# Completing, reweighting and clipping the metric
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int}

def actual (A : Layout X Y) (w : Y → Int) (M : Nat) : Graph X :=
  fun x y c => ∃ d, w d ≠ (M : Int) ∧ A.End d = x ∧ A.vertex d = y ∧ w d = c

theorem subset (A : Layout X Y) (w : Y → Int) (M : Nat) :
    ∀ x y c, actual A w M x y c → network A w x y c :=
  fun _ _ _ ⟨d,_,h⟩ => ⟨d,h⟩

def Trips (A : Layout X Y) (H : Graph X) (W : Nat) :=
  ∀ d, ∃ a b, Walk H (A.End d) (A.vertex d) a ∧ Walk H (A.vertex d) (A.End d) b ∧
    a+b ≤ (W : Int)

theorem completed (I : Index X n) (full : Reaches (actual A w M))
    (bounded : ∀ x y c, actual A w M x y c → c ≤ (W : Int)) (large : n*W ≤ M) :
    Simulates (actual A w M) (network A w) id := by
  rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
  by_cases e : w d = (M : Int)
  · obtain ⟨_,p⟩ := full (A.End d) (A.vertex d)
    obtain ⟨i,q,t⟩ := p.bounded I bounded
    exact ⟨_,q,by omega⟩
  exact ⟨_,.one ⟨d,e,rfl,rfl,rfl⟩,Int.le_refl _⟩

theorem no_negative {H D : Graph X} (s : Safe H) (a : Simulates H D id) : Safe D := by
  intro x c p
  obtain ⟨d,u,t⟩ := p.project a
  exact Int.le_trans (s _ _ u) t

def cheap (A : Layout X Y) (w : Y → Int) (p : X → Int) (W : Nat) (d : Y) :=
  min (W : Int) (w d + p (A.vertex d) - p (A.End d))

variable {H : Graph X} {p : X → Int}

theorem cheap_bounds (f : Feasible (network A w) p) (W : Nat) (d : Y) :
    0 ≤ cheap A w p W d ∧ cheap A w p W d ≤ (W : Int) := by
  have h := f _ _ _ ⟨d,rfl,rfl,rfl⟩
  unfold cheap
  omega

theorem fast_path (f : Feasible H p) (q : Trips A H W) (d : Y) :
    ∃ c, Walk (shift H p) (A.End d) (A.vertex d) c ∧ c ≤ (W : Int) := by
  obtain ⟨a,b,h,r,u⟩ := q d
  have := f.walk r
  exact ⟨_,shifted p h,by omega⟩

theorem backward (a : Simulates H (network A w) id) (f : Feasible H p) (q : Trips A H W) :
    Simulates (shift H p) (network A (cheap A w p W)) id := by
  rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
  rcases Int.le_total (W : Int) (w d+p (A.vertex d)-p (A.End d)) with hi|lo
  · rw [cheap,Int.min_eq_left hi]
    exact fast_path f q d
  obtain ⟨c,m,h⟩ := a _ _ _ ⟨d,rfl,rfl,rfl⟩
  refine ⟨_,shifted p m,?_⟩
  simp only [cheap,id];omega

theorem forward (a : ∀ x y c, H x y c → network A w x y c) (p : X → Int) (W : Nat) :
    Simulates (network A (cheap A w p W)) (shift H p) id := by
  rintro x y _ ⟨c,h,rfl⟩
  obtain ⟨d,rfl,rfl,rfl⟩ := a _ _ _ h
  exact ⟨_,.one ⟨d,rfl,rfl,rfl⟩,Int.min_le_right ..⟩

theorem equiv_dist {H D : Graph X} (a : Simulates H D id) (b : Simulates D H id)
    (h : Shortest D x y c) : Shortest H x y c := by
  obtain ⟨z,t,l⟩ := h.1.project a
  have low (d) (q : Walk H x y d) : c ≤ d := by
    obtain ⟨k,w,hk⟩ := q.project b
    exact Int.le_trans (h.2 _ w) hk
  exact ⟨Int.le_antisymm l (low z t) ▸ (show Walk H x y z from t),low⟩

theorem unclip {δ : X → X → Int} (a : Simulates H (network A w) id)
    (sub : ∀ x y c, H x y c → network A w x y c) (q : Trips A H W)
    (f : Feasible (network A w) p) (r : Realizes (network A (cheap A w p W)) δ) :
    Realizes H (fun x y => δ x y + p x - p y) :=
  fun x y => unprice (equiv_dist (backward a (fun x y c h => f x y c (sub _ _ _ h)) q)
    (forward sub p W) (r x y))

end Diameter.Price
