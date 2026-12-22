module
public import Reach.RailPieces

@[expose] public section

/-! One static record per node. It contains a contour index, signed cards, and references to the children paired with their computed switching tables. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

noncomputable section
abbrev Ref := Nat × Bay.Clamp
abbrev Plan := Bay.Index × Weld.Cards × List Ref

def instructions (N M : Tree Nat) (R : Foil.Sheet) :=
  (down R M).map fun i => (i,Bay.clamp (slice N R) (sheet R.reverse M i))
def plan (N M : Tree Nat) (leaf : Bool) (R : Foil.Sheet) : Plan :=
  (Bay.seatsOf (slice N R),(strips N M leaf R).map (Weld.card (slice N R)),
    if leaf then [] else instructions N M R)
def record (S T k i) := plan (here S T k) (prev S T k) (decide (k=0)) (localRows S T k i)
def task (w : Plan) (f : Nat → Sweeps.Mesh) : Weld.Task :=
  (w.2.1,w.2.2.map fun c => (c.2,f c.1))

def loc (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (S T k i) :=
  Weld.front (graph p v j) (areaOf p v j S T k i)
def physical (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (u : E → Nat)
    (D : PredV (Dart (Rail E))) (S T k i) :=
  Weld.main (graph p v j) (areaOf p v j S T k i) D
    (Bay.volt (graph p v j) (edge u j) (page S T k i))
def summary (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (u : E → Nat)
    (D : PredV (Dart (Rail E))) (S T k i) :=
  Weld.Holds (physical p v j u D S T k i) (loc p v j S T k i)

theorem refs (S T k i) :
    (record S T k i).2.2.map Prod.fst = children S T k i := by
  simp [record,plan,children,instructions,localRows,here,prev,depend]
  split <;> simp [Function.comp_def]

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem commands :
    (record S T k i).2.2 = (children S T k i).map
      (fun z => (z,Bay.clamp (page S T k i) (page S T (k-1) z))) := by
  rw [record,plan,children]
  simp only [decide_eq_true_eq]
  split
  · rfl
  apply List.map_congr_left
  intro z m
  change (_,Bay.clamp _ (slice _ (groupOf _ _ _))) = _
  rw [show groupOf (localRows S T k i).reverse (prev S T k) z =
    groupOf S (layer S T (k-1)) z from g.dep_equal m]
  rfl

theorem cards :
    Weld.CardsFor (graph p v j) (dart j) (areaOf p v j S T k i) (small p v j S T k i)
      (Bay.volt (graph p v j) (edge u j) (page S T k i)) (record S T k i).2.1 :=
  Weld.make_cards (r:=rot r) (R:=own S T k i) (page S T k i) g.own_spec

theorem entries (f : Nat → Sweeps.Mesh) (w) :
    w ∈ (task (record S T k i) f).2 ↔ ∃ c : Child S T k i,
      (Bay.clamp (page S T k i) (page S T (k-1) c.val),f c.val) = w := by
  simp only [task,g.commands,List.map_map,List.mem_map,Function.comp_apply]
  exact ⟨fun ⟨x,m,e⟩ => ⟨⟨x,m⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩⟩
end Base
end

end Reach.Rails
