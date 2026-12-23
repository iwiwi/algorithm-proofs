module

public import Diameter.Rotation.QInverse

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Connectivity, duality and spanning trees on dart sets. The same
    declarations apply to multigraphs and the dual layout. -/
namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {x y z : V} {S T : D → Prop}
  {n h f : Nat}

def mirror (A : Layout V D) (face : D → F) : Layout F D :=
  ⟨face,A.rev,A.next⟩

theorem next_mirror (ok : A.Valid face) : (A.mirror face).next = A.rot := by
  funext d
  simp [mirror,next,ok.dual]

theorem twice (ok : A.Valid face) : (A.mirror face).mirror A.vertex = A := by
  unfold mirror
  have e := next_mirror ok
  exact congrArg (fun t => Layout.mk A.vertex A.rev t) e

def Sym (A : Layout V D) (S : D → Prop) :=
  ∀ d, S d ↔ S (A.rev d)

def Spans (A : Layout V D) (S : D → Prop) :=
  ∀ P : V → Prop, (∀ d, S d → P (A.vertex d) → P (A.vertex (A.rev d))) →
    ∀ x y, P x → P y

def End (A : Layout V D) (d : D) := A.vertex (A.rev d)

theorem full (ok : A.Valid face) : A.Spans (fun _ => True) :=
  fun P h => ok.link P (fun d => h d trivial)

theorem uniform {P : V → Prop} (ok : A.Spans S)
    (closed : ∀ d, S d → (P (A.vertex d) ↔ P (A.End d))) (x y : V) :
    P x ↔ P y :=
  ⟨ok P (fun d hd => (closed d hd).mp) x y,ok P (fun d hd => (closed d hd).mp) y x⟩

theorem mirror_link (ok : A.Valid face) : (A.mirror face).Linked := by
  intro p closed x y
  change (∀ d, p (face d) → p (face (A.rev d))) at closed
  have star : ∀ d e, A.vertex d = A.vertex e → p (face d) → p (face e) := by
    intro d e same
    apply Along.transport (fun i => p (face i)) _ ((ok.stars.iff _ _).mp same)
    intro i hi
    have step := ok.regions.fixed (A.rev i)
    rw [next,ok.dual] at step
    exact step.symm ▸ closed i hi
  obtain ⟨d,rfl⟩ := ok.regions.full x
  obtain ⟨e,rfl⟩ := ok.regions.full y
  intro a
  let pred (v : V) := ∀ d, A.vertex d = v → p (face d)
  have h : ∀ d, pred (A.vertex d) → pred (A.vertex (A.rev d)) :=
    fun i h j same => star _ _ same.symm (closed i (h _ rfl))
  have predD : pred (A.vertex d) := fun i eq => star _ _ eq.symm a
  exact ok.link _ h _ (A.vertex e) predD e rfl

theorem Valid.mirror (ok : A.Valid face) : (A.mirror face).Valid A.vertex where
  dual := ok.dual
  different := ok.different
  stars := ok.regions
  regions := by rw [next_mirror ok]; exact ok.stars
  link := mirror_link ok

def Sphere.mirror (a : A.Sphere face n h f) : (A.mirror face).Sphere A.vertex f h n :=
  ⟨a.toValid.mirror,a.faces,a.darts,a.vertices,by have := a.euler; omega⟩

inductive Route (A : Layout V D) (S : D → Prop) (x : V) : V → Nat → Prop
  | nil : Route A S x x 0
  | add {n : Nat} (d : D) (e : S d) (p : Route A S x (A.vertex d) n) :
    Route A S x (A.End d) (n+1)

theorem Route.follow {i : Nat} (q : A.Route S x y i) (p : V → Prop)
    (step : ∀ d, S d → p (A.vertex d) → p (A.End d)) (start : p x) : p y := by
  induction q with
  | nil => exact start
  | add d e _ ih => exact step d e ih

theorem Route.map {i : Nat} (q : A.Route S x y i) (le : ∀ d, S d → T d) :
    A.Route T x y i := by
  induction q with
  | nil => exact .nil
  | add d e _ ih => exact .add d (le d e) ih

theorem Route.concat {i j : Nat} (p : A.Route S x y i) (q : A.Route S y z j) :
    A.Route S x z (i+j) := by
  induction q with
  | nil => exact p
  | add d e _ ih => exact .add d e ih

theorem Route.turn {i : Nat} (p : A.Route S x y i) (ok : A.Valid face) (sym : A.Sym S) :
    A.Route S y x i := by
  induction p with
  | nil => exact .nil
  | @add n d e _ ih =>
    have h := Route.add (A:=A) (A.rev d) ((sym d).mp e) .nil
    have eq : A.End (A.rev d) = A.vertex d := by rw [End,ok.dual]
    rw [eq] at h
    rw [Nat.add_comm]
    exact h.concat ih

theorem walk (span : A.Spans S) (x y : V) : ∃ i, A.Route S x y i := by
  refine span (fun y => ∃ i, A.Route S x y i) ?_ x y ⟨0,.nil⟩
  rintro d e ⟨i,hi⟩
  exact ⟨i+1,.add d e hi⟩

theorem shortest (span : A.Spans S) (x y : V) :
    ∃ i, A.Route S x y i ∧ ∀ j, A.Route S x y j → i ≤ j := by
  obtain ⟨_,p⟩ := walk span x y
  exact least_witness (A.Route S x y) p

end Planar.QCircuit.Layout
