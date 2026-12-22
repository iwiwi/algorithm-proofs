module
public import Reach.RoundTasks

@[expose] public section

/-! A greedy scan marks both endpoints by the smaller of their current numerical identifiers. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def busy (M : Tree Nat) (a : DF.Call) := (M.get a.1).isSome || (M.get a.2).isSome
def twinSet (M : Tree Nat) (a : DF.Call) :=
  let w := some (Nat.min a.1 a.2)
  (M.set a.1 w).set a.2 w
def offer (M : Tree Nat) (a : DF.Call) := if busy M a then M else twinSet M a
def greedy (A : Wave.Arcs) := A.foldl offer (.tip : Tree Nat)

def lower (p : Ends V E) (v : V → Nat) (N : Tree Nat) (e : E) :=
  Nat.min (partId v N (p e).1) (partId v N (p e).2)

structure Marks (p : Ends V E) (v : V → Nat) (B : V → VertexTree V)
    (N : Tree Nat) (m : PredV E) (M : Tree Nat) : Prop where
  free : ∀ x, ¬hits p B m x → M.get (partId v N x) = none
  held : ∀ x e, m e → meets (qends p B) e (rep B x) →
    M.get (partId v N x) = some (lower p v N e)

theorem initial_marks (p : Ends V E) (v : V → Nat) (B : V → VertexTree V) (N : Tree Nat) :
    Marks p v B N (fun _ => False) .tip :=
  ⟨fun _ _ => Tree.tip_get _,fun _ _ h => h.elim⟩

namespace Marks
variable (t : Marks p v B N m M)
include t

theorem used (x : V) : (M.get (partId v N x)).isSome = true ↔ hits p B m x := by
  constructor
  · intro w
    exact Classical.byContradiction fun h => by rw [t.free x h] at w; contradiction
  rintro ⟨e,l,d⟩
  rw [t.held _ _ l d]
  rfl

theorem test (j : joins p e x y) : busy M (partId v N x,partId v N y) = true ↔
    blocked (qends p B) m e := by
  rw [busy,Bool.or_eq_true]
  change _ ↔ covered _ _ (rep B (p e).1) ∨ covered _ _ (rep B (p e).2)
  simp only [t.used,hits]
  rcases j with j|j <;> simp only [j,or_comm]

omit t in
open Classical in
theorem both (q : Names v B N) (a : joins p e x y) (z : V) :
    (twinSet M (partId v N x,partId v N y)).get (partId v N z) =
      if meets (qends p B) e (rep B z) then some (lower p v N e) else M.get (partId v N z) := by
  simp only [twinSet,Tree.get_set]
  have d := q.ids x z
  have g := q.ids y z
  rcases a with a|a <;> simp only [meets,qends,relabel,lower,a] <;>
    grind [Nat.min_comm]

end Marks

end Reach.Bracket
