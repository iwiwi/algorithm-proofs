module

public import Diameter.Price.TriPrice
public import Diameter.Fallback

@[expose] public section

/-!
# Using the triangulation routine with signed weights
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int}

def raiseBy (w : Y → Int) (M : Nat) (d : Y) := w d + (M : Int)

def transfer {V D : Type} {G : Layout V D} (o : Origin G) (M n : Nat) (d : D) : Int :=
  if o.arc d then o.w d - (M : Int) else (n*M : Nat) + ((n*M : Nat) : Int)

variable (p : Padded A (raiseBy w M) W)

theorem project (n : Nat) {b : p.X → Int}
    (g : Feasible (network p.G (transfer p.o M n)) b) :
    Feasible (network A w) (fun x => b (p.lift x).val) := by
  rintro x y _ ⟨d,rfl,rfl,rfl⟩
  obtain ⟨e,q,_,a,t,c⟩ := (p.keep.arcs ..).mp ⟨d,rfl,rfl,rfl⟩
  have s := g _ _ _ ⟨e,a,t,rfl⟩
  rw [transfer,ite_eq_left q,c,raiseBy,Int.add_sub_cancel] at s
  exact s

theorem protect (n : Nat) {b : X → Int}
    (g : Feasible (network A w) b) (small : ∀ x, (b x).natAbs ≤ n*M) :
    Safe (network p.G (transfer p.o M n)) := by
  let q (x : p.X) := if e : p.o.point x then b (p.back ⟨x,e⟩) else 0
  have tiny (x : p.X) : (q x).natAbs ≤ n*M := by
    unfold q
    split
    · exact small _
    simp
  apply Feasible.safe (p:=q)
  rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
  rw [transfer]
  split
  next a =>
    have tail : p.o.point (p.G.End d) := p.o.head _ (by rw [p.o.flip]; exact a)
    let x : p.o.Point := ⟨_,tail⟩
    let y : p.o.Point := ⟨_,p.o.head d a⟩
    have arc := p.keep.arcs (p.back x) (p.back y) (p.o.w d)
    rw [p.keep.right,p.keep.right] at arc
    obtain ⟨e,u,v,t⟩ := arc.mpr ⟨d,a,trivial,rfl,rfl,rfl⟩
    have hit : network A w (p.back x) (p.back y) (w e) := ⟨e,u,v,rfl⟩
    rw [←t,raiseBy,Int.add_sub_cancel]
    unfold q
    rw [dite_eq_left tail,dite_eq_left (p.o.head d a)]
    exact g _ _ _ hit
  have := tiny (p.G.End d)
  have := tiny (p.G.vertex d)
  omega

theorem transfer_safe (S : A.Sphere face n h f) (safe : Safe (network A w))
    (hi : ∀ d, w d ≤ (M : Int)) (d : Y) :
    Safe (network p.G (transfer p.o M n)) := by
  have ok : Safe (Seeded.net (Direct.arcs A S.darts w)) := by
    rw [Direct.presentation];exact safe
  obtain ⟨b,g⟩ := admits S.vertices ok
  rw [Direct.presentation] at g
  apply protect p n (b:=fun x => b x-b (A.vertex d))
  · intro x y c e; have := g _ _ _ e;dsimp only;omega
  intro x
  refine g.normalized S.vertices (reachable S.toValid _) ?_ _ _
  rintro _ _ _ ⟨e,_,_,rfl⟩
  exact hi e

end Diameter.Price
