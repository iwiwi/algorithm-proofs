module
public import Reach.RoundDegrees

@[expose] public section

/-! The list presented to the greedy matching contains all and only eligible pairs, in both directions. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def allowed (D : Tree Nat) (a : Cotree.Item) :=
  decide (size D a.1 + size D a.2.1 ≤ 4)
def jobs (G : Cotree.Items) := Cotree.erase (G.filter (allowed (sizes G)))

variable [DecidableEq V]
def fits (p : Ends V E) (L : List E) (B : V → VertexTree V) :=
  eligible (qends p B) (member (live p L B)) (qdeg p L B)

namespace Stage
variable (s : Stage p r u v j S T L B N k)
include s

theorem possible (l : e ∈ live p L B) (a : joins p e x y) :
    allowed (sizes (arcs S T N)) (partId v N x,partId v N y,u e) = true ↔ fits p L B e := by
  change decide (size _ (partId v N x) + size _ (partId v N y) ≤ 4) = true ↔ _
  rw [decide_eq_true_eq,s.size_at l a,s.size_at l a.symm]
  simp only [fits,eligible,member,l,true_and,qends,relabel]
  rcases a with a|a <;> simp [a,Nat.add_comm]

theorem tasks {z : DF.Call} (t : z ∈ jobs (arcs S T N)) :
    ∃ e x y, fits p L B e ∧ joins p e x y ∧ (partId v N x,partId v N y) = z := by
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
  obtain ⟨c,h⟩ := List.mem_filter.mp m
  obtain ⟨e,x,y,l,j,rfl⟩ := s.origin c
  exact ⟨_,_,_,(s.possible l j).mp h,j,rfl⟩

theorem present (h : fits p L B e) :
    (partId v N (p e).1,partId v N (p e).2) ∈ jobs (arcs S T N) :=
  List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨s.pushed h.1 (.inl rfl),
    (s.possible h.1 (.inl rfl)).mpr h⟩,rfl⟩

end Stage

end Reach.Bracket
