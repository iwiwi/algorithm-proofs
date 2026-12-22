module
public import Planar.QAlternation

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.Reporting
open scoped Classical

variable {V F D : Type} {n h f m : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {x y z : V} {t : Nat}

def network (A : Layout V D) : Graph V D := ⟨A.vertex,A.End⟩

def Distances (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) :=
  ∀ x y, Exact A.network w x y (some (δ x y))

theorem turn_walk (ok : A.Valid face) (p : Walk A.network w x y t) :
    Walk A.network (w ∘ A.rev) y x t := by
  induction p with
  | nil => exact .nil _
  | @cons t k d p ih =>
    have q := Walk.cons (G:=A.network) (w:=w ∘ A.rev) (A.rev d) (.nil _)
    change Walk A.network _ (A.End d) (A.End (A.rev d)) (w (A.rev (A.rev d)) + 0) at q
    rw [show A.End (A.rev d) = A.vertex d by rw [End,ok.dual],ok.dual,Nat.add_zero] at q
    rw [Nat.add_comm]
    exact ih.append q

theorem distances (ok : A.Valid face) (w : D → Nat) : ∃ δ, A.Distances w δ := by
  have all (x y : V) : ∃ d, Exact A.network w x y (some d) := by
    let P u := ∃ d, Walk A.network w x u d
    have step : ∀ d, P (A.vertex d) → P (A.End d) := by
      rintro d ⟨u,h⟩
      exact ⟨_,h.append (.cons d (.nil _))⟩
    obtain ⟨_,walk⟩ := ok.link P step x y ⟨0,.nil _⟩
    obtain ⟨d,_,h⟩ := walk.shorten
    exact ⟨d,h⟩
  exact ⟨fun x y => (all x y).choose,fun x y => (all x y).choose_spec⟩

namespace Distances
variable (E : A.Distances w δ)
include E

theorem reverse (ok : A.Valid face) : A.Distances (w ∘ A.rev) (fun x y => δ y x) := by
  intro u v
  refine ⟨turn_walk ok (E v u).1,?_⟩
  intro c path
  have h := turn_walk ok path
  have e : (w ∘ A.rev) ∘ A.rev = w := by funext d; simp [ok.dual]
  rw [e] at h
  exact (E v u).2 _ h

theorem zero (x : V) : δ x x = 0 := Nat.eq_zero_of_le_zero ((E x x).2 _ (.nil x))

theorem triangle (x y z : V) : δ x z ≤ δ x y + δ y z :=
  (E x z).2 _ ((E x y).1.append (E y z).1)

theorem single (d : D) : δ (A.vertex d) (A.End d) ≤ w d := by
  have h := (E (A.vertex d) (A.End d)).2 _ (.cons d (.nil _))
  simpa only [Nat.add_zero] using h

theorem forward (d : D) (z : V) : δ (A.vertex d) z ≤ w d + δ (A.End d) z :=
  Nat.le_trans (E.triangle _ _ _) (Nat.add_le_add_right (E.single d) _)

theorem path {P : V → Prop} (step : ∀ d, δ (A.vertex d) z = w d + δ (A.End d) z →
    P (A.vertex d) → P (A.End d)) (a : P x) : A.Component P x z := by
  have local_path : ∀ u c, Walk A.network w u z c → c = δ u z → P u → A.Component P u z := by
    intro u c p
    generalize t : z = v at p
    induction p with
    | nil y =>
      subst y
      exact fun _ h => Component.self _ h
    | @cons v c d q ih =>
      subst v
      intro e h
      change w d + c = δ (A.vertex d) z at e
      have lower := (E (A.End d) z).2 c q
      have upper := E.forward d z
      have k : δ (A.vertex d) z = w d + δ (A.End d) z := by omega
      have l := step d k h
      have tail := ih rfl (by change c = δ (A.End d) z; omega) l
      exact ⟨h,tail.2.1,fun Q i => (i d h l).trans (tail.2.2 Q i)⟩
  exact local_path x _ (E x z).1 rfl a

theorem cell {P : V → Prop} (z : V) (step : ∀ d, δ (A.vertex d) z = w d + δ (A.End d) z →
    P (A.vertex d) → P (A.End d)) : A.Connected P := by
  intro Q ins x y a b
  exact ((E.path step a).2.2 Q ins).trans ((E.path step b).2.2 Q ins).symm

theorem pref (x y : V) (c : Int) (tie : Bool) : A.Connected (fun v =>
    (δ v x : Int) - δ v y < c ∨ ((δ v x : Int) - δ v y = c ∧ tie = true)) := by
  apply E.cell x
  intro d eq p
  have h := E.forward d y
  cases tie <;> simp at p ⊢ <;> omega

theorem other_pref (x y : V) (c : Int) (tie : Bool) : A.Connected (Neg (fun v =>
    (δ v x : Int) - δ v y < c ∨ ((δ v x : Int) - δ v y = c ∧ tie = true))) := by
  apply E.cell y
  intro d eq p
  have h := E.forward d x
  unfold Neg at *
  cases tie <;> simp at p ⊢ <;> omega

theorem facial (G : A.Sphere face n h f) (L : A.Listing face m)
    (x y : V) (c : Int) (tie : Bool) :
    NoFour (fun i => (δ (L.point i) x : Int) - δ (L.point i) y < c ∨
      ((δ (L.point i) x : Int) - δ (L.point i) y = c ∧ tie = true)) m :=
  L.no_four G (E.pref x y c tie) (E.other_pref x y c tie)

theorem circular (G : A.Sphere face n h f) (L : A.Listing face m)
    (x y : V) : Circular (fun i => (δ (L.point i) x : Int) - δ (L.point i) y) m := by
  intro c
  have p := E.facial G L x y (c+1) false
  simpa only [Bool.false_eq_true,and_false,or_false,Int.lt_add_one_iff] using p

end Distances
end Planar.QCircuit.Layout
