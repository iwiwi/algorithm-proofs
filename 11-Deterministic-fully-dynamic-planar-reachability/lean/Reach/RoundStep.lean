module
public import Reach.RoundParent

@[expose] public section

/-! Write all parent identifiers back by original port label. The table is complete even for vertices with no selected incidences. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def parents (G : Cotree.Items) := greedy (jobs G)
def assign (N M : Tree Nat) (a : Foil.Row) :=
  ((Foil.out a).1,atId M (atId N (Foil.out a).1))
def remap (S : Foil.Sheet) (N M : Tree Nat) := table (S.map (assign N M))
def tick (S : Foil.Sheet) (T : Foil.Tags) (N : Tree Nat) :=
  remap S N (parents (arcs S T N))

def covers (p : Ends V E) := ∀ x, ∃ a, site p a = x

theorem stored (c : covers p) (t : Foil.Table p r u v j S) (N M : Tree Nat) (x : V) :
    (remap S N M).get (v x) = some (atId M (partId v N x)) := by
  apply table_unique
  intro a
  constructor
  · intro l
    obtain ⟨d,k,h⟩ := List.mem_map.mp l
    have e : (Foil.out d).1 = v x := congrArg Prod.fst h
    have w : atId M (atId N (Foil.out d).1) = a := congrArg Prod.snd h
    rw [e] at w
    exact w
  rintro rfl
  obtain ⟨a,rfl⟩ := c x
  exact List.mem_map.mpr ⟨_,t.row a,rfl⟩

theorem read (c : covers p) (t : Foil.Table p r u v j S) (N M : Tree Nat) (x : V) :
    partId v (remap S N M) x = atId M (partId v N x) := by
  rw [partId,atId,stored c t,Option.getD_some]

variable [DecidableEq V]

theorem Stage.tick (s : Stage p r u v j S T L B N k) (c : covers p) :
    ∃ m, full p L B m ∧ Stage p r u v j S T L (contract p B m) (Bracket.tick S T N) (k+1) := by
  obtain ⟨m,h,q⟩ := s.maximal
  have b := made s.parts h.toMatching
  refine ⟨m,h,⟨s.table,s.chosen,s.nodup,b,⟨fun x y => ?_⟩⟩⟩
  rw [Bracket.tick,read c s.table,read c s.table,b.eq]
  exact s.contracts h.toMatching q _ _

end Reach.Bracket
