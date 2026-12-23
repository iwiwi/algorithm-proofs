module

public import Diameter.Diagram

@[expose] public section

/-!
# Parent paths as immutable concatenation trees

A route stores the vertices reached by its steps, excluding its start.
A jump also stores the endpoint and the number of original steps, so
two jumps can be joined without traversing either route.
-/

namespace Diameter.Climb

open Planar.QCircuit

inductive Route (V : Type) where
  | empty
  | one (x : V)
  | node (length : Nat) (a b : Route V)

structure Jump (V : Type) where
  dest : V
  len : Nat
  path : Route V

variable {V D : Type} {A : Layout V D} {t : A.Tree} {x y : V}
    {p q : Jump V} {i j : Nat}

def Route.height : Route V → Nat
  | .empty | .one _ => 0
  | .node _ a b => max a.height b.height + 1

def Route.get (fallback : V) : Route V → Nat → Meter V
  | .empty, _ => ⟨fallback,1⟩
  | .one x, _ => ⟨x,1⟩
  | .node k a b, i =>
    if i ≤ k then (a.get fallback i).add 1 else (b.get fallback (i-k)).add 1

def stay (x : V) : Jump V := ⟨x,0,.empty⟩
def step (x : V) : Jump V := ⟨x,1,.one x⟩

def join (u v : Jump V) : Jump V :=
  ⟨v.dest,u.len+v.len,.node u.len u.path v.path⟩

theorem Route.cost (fallback : V) (r : Route V) (i : Nat) :
    (r.get fallback i).work ≤ 1+r.height := by
  induction r generalizing i with
  | empty => simp [get,height]
  | one => simp [get,height]
  | node k a b ih jh =>
    have := ih i
    have := jh (i-k)
    simp only [get,height]
    split <;> rw [Meter.add_work] <;> omega

structure Valid (t : A.Tree) (x : V) (p : Jump V) : Prop where
  under : t.Under p.dest x
  length : t.depth p.dest + p.len = t.depth x
  find : ∀ z i, 0 < i → i ≤ p.len →
    t.Under (p.path.get z i).out x ∧ t.depth (p.path.get z i).out + i = t.depth x

theorem Valid.stay (t : A.Tree) (x : V) : Valid t x (stay x) :=
  ⟨.self,rfl,by intro _ i hi le; change i ≤ 0 at le; omega⟩

theorem Valid.direct (t : A.Tree) (ne : x ≠ t.root) (par : t.parent x = y) :
    Valid t x (step y) := by
  subst y
  have go : t.Under (t.parent x) x := .child _ ne .self
  refine ⟨go,(t.rise x ne).symm,?_⟩
  intro z i lo hi
  change i ≤ 1 at hi
  rw [show i = 1 by omega]
  exact ⟨go,(t.rise x ne).symm⟩

theorem Valid.concat (first : Valid t x p) (second : Valid t p.dest q) :
    Valid t x (join p q) := by
  have := first.length
  have := second.length
  refine ⟨second.under.trans first.under,by simp only [join]; omega,?_⟩
  intro z i lo hi
  change i ≤ p.len+q.len at hi
  simp only [join,Route.get]
  split
  · exact first.find z i lo (by assumption)
  obtain ⟨u,eq⟩ := second.find z (i-p.len) (by omega) (by omega)
  exact ⟨u.trans first.under,by rw [Meter.add_out]; omega⟩

theorem Valid.length_le (ok : Valid t x p) : p.len ≤ t.depth x := by
  have := ok.length
  omega

theorem Valid.dest_eq (ok : Valid t x p) (zero : p.len = 0) : p.dest = x := by
  apply ok.under.same .self
  have := ok.length
  omega

end Diameter.Climb
