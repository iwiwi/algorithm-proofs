module
public import Reach.ClassCount

@[expose] public section

/-! Cutting or joining two cycles of a finite permutation. The swap
acts on images, hence the two named darts start the new intervals. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y : Type}

abbrev Orbit (f : X → X) := Path (Step f)
noncomputable def cycles (f : X → X) := parts (Orbit f)

variable {f g : X → X} {x y a b : X}

theorem orbit_edge (f : X → X) (x : X) : Orbit f x (f x) := .edge rfl

theorem orbit_const {k : X → Y} (h : ∀ x, k (f x) = k x) (t : Orbit f x y) :
    k x = k y := by
  induction t with
  | nil => rfl
  | step _ e ih => exact ih.trans ((h _).symm.trans (congrArg k e))

theorem orbit_map {k : X → Y} {u : Y → Y}
    (h : ∀ x, k (f x) = u (k x)) (t : Orbit f x y) : Orbit u (k x) (k y) := by
  induction t with
  | nil => exact .nil
  | step _ e ih => exact ih.step ((h _).symm.trans (congrArg k e))

theorem orb_rev [Listed X] (i : Inject f) (p : Orbit f x y) : Orbit f y x :=
  symmetry i (enum X) all p

theorem orb_eq [Listed X] (i : Inject f) : Orbit f x = Orbit f y ↔ Orbit f x y := by
  refine ⟨fun e => (congrFun e y).symm ▸ (show Orbit f y y from .nil),fun h => ?_⟩
  funext z; apply propext
  exact ⟨fun u => (orb_rev i h).trans u,fun u => h.trans u⟩

theorem orb_congr [Listed X] (i : Inject f) (j : Inject g)
    (h : ∀ x y, Orbit f x y ↔ Orbit g x y) : cycles f = cycles g :=
  parts_eq (fun x y => by rw [orb_eq i,orb_eq j,h])

open Classical in
noncomputable def trade (a b x : X) := if x = a then b else if x = b then a else x

theorem trade_left (a b : X) : trade a b a = b := by simp [trade]
theorem trade_right (a b : X) : trade a b b = a := by
  by_cases e : b = a <;> simp [trade,e]

theorem trade_else {x a b : X} (q : x ≠ a) (u : x ≠ b) : trade a b x = x := by
  simp [trade,q,u]

theorem trade_twice (a b x : X) : trade a b (trade a b x) = x := by
  by_cases h : x = a
  · rw [h,trade_left,trade_right]
  by_cases u : x = b
  · rw [u,trade_right,trade_left]
  rw [trade_else h u,trade_else h u]

theorem trade_sym (a b : X) : trade a b = trade b a := by
  funext x
  by_cases h : x = a
  · rw [h,trade_left,trade_right]
  by_cases u : x = b
  · rw [u,trade_right,trade_left]
  rw [trade_else h u,trade_else u h]

theorem trade_inj (a b : X) : Inject (trade a b) := by
  intro x y e
  rw [←trade_twice a b x,←trade_twice a b y,e]

noncomputable def turn (f : X → X) (a b x : X) := trade a b (f x)

theorem turn_inj (i : Inject f) (a b : X) : Inject (turn f a b) :=
  fun {_ _} h => i (trade_inj a b h)

theorem turn_sym (f : X → X) (a b : X) : turn f a b = turn f b a := by
  funext x; rw [turn,trade_sym]; rfl

theorem turn_twice (f : X → X) (a b : X) : turn (turn f a b) a b = f := by
  funext x; exact trade_twice _ _ _

theorem turn_const {k : X → Y} (h : ∀ x, k (f x) = k x) (e : k a = k b) :
    ∀ x, k (turn f a b x) = k x := by
  intro x
  rw [turn,←h x]
  by_cases v : f x = a
  · rw [v,trade_left,e]
  by_cases u : f x = b
  · rw [u,trade_right,e]
  rw [trade_else v u]

theorem turn_keep (h : ¬Orbit f a b) (s : Orbit f a x) :
    Orbit (turn f a b) a x := by
  induction s with
  | nil => exact .nil
  | @step x y t e ih =>
    cases e
    by_cases l : f x = a
    · rw [l]; exact .nil
    have n : f x ≠ b := fun q => h (q ▸ t.step (v:=f x) rfl)
    exact ih.step (trade_else l n)

variable [Listed X]

theorem turn_join (i : Inject f) (h : ¬Orbit f a b) : Orbit (turn f a b) a b := by
  obtain ⟨x,u⟩ := onto_inj (f:=f) i a
  have k : Orbit f x a := .edge u
  exact (turn_keep h (orb_rev i k)).step (by rw [Step,turn,u,trade_left])

theorem turn_lift (i : Inject f) (h : ¬Orbit f a b) (s : Orbit f x y) :
    Orbit (turn f a b) x y := by
  have ab := turn_join i h
  have ba := orb_rev (turn_inj i a b) ab
  apply s.expand
  rintro u v e
  cases e
  have edge := orbit_edge (turn f a b) u
  by_cases l : f u = a
  · rw [l]; rw [turn,l,trade_left] at edge; exact edge.trans ba
  by_cases m : f u = b
  · rw [m]; rw [turn,m,trade_right] at edge; exact edge.trans ab
  exact .edge (trade_else l m)

theorem turn_cases (i : Inject f) (h : ¬Orbit f a b) :
    Orbit (turn f a b) x y ↔ Orbit f x y ∨ (Orbit f x a ∧ Orbit f y b) ∨
      (Orbit f x b ∧ Orbit f y a) := by
  have pair := turn_join i h
  refine ⟨fun k => ?_,?_⟩
  · induction k with
    | nil => exact .inl .nil
    | @step u v t e ih =>
      have edge := orbit_edge f u
      cases e
      by_cases l : f u = a
      · rw [turn,l,trade_left]
        rw [l] at edge
        rcases ih with t|⟨_,w⟩|⟨w,_⟩
        · exact .inr (.inl ⟨t.trans edge,.nil⟩)
        · exact (h ((orb_rev i edge).trans w)).elim
        exact .inl w
      by_cases m : f u = b
      · rw [turn,m,trade_right]
        rw [m] at edge
        rcases ih with t|⟨w,_⟩|⟨_,w⟩
        · exact .inr (.inr ⟨t.trans edge,.nil⟩)
        · exact .inl w
        exact (h ((orb_rev i w).trans edge)).elim
      rw [turn,trade_else l m]
      exact ih.imp (fun w => w.trans edge) (Or.imp
        (fun w => ⟨w.1,(orb_rev i edge).trans w.2⟩)
        (fun w => ⟨w.1,(orb_rev i edge).trans w.2⟩))
  rintro (t|⟨l,r⟩|⟨l,r⟩)
  · exact turn_lift i h t
  · exact ((turn_lift i h l).trans pair).trans (turn_lift i h (orb_rev i r))
  exact ((turn_lift i h l).trans (orb_rev (turn_inj i _ _) pair)).trans
    (turn_lift i h (orb_rev i r))

theorem join_count (i : Inject f) (h : ¬Orbit f a b) :
    cycles (turn f a b) + 1 = cycles f := by
  apply merge_count (a:=a) (b:=b) (fun eq => h ((orb_eq i).mp eq))
  intro x y
  simp only [orb_eq (turn_inj i _ _),orb_eq i,turn_cases i h]

end Reach.Wagner
