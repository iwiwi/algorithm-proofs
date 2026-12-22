module
public import Reach.RoundParts

@[expose] public section

/-! The component constructors produce all the hypotheses needed for the numerical hierarchy, with the same edge identifiers used for the shared reserve. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

variable [DecidableEq V] {K : List E} {R : Nat}
theorem from_sheet (s : Foil.Table p r u v j S)
    (a : Universe U) (nd : K.Nodup) (all : ∀ e, e ∈ K) (c : Cubic p K)
    (b : covers p) (w : Foil.Planted p K u T R S.length) :
    ∃ L, Tower p r u v j S T L U := by
  classical
  let L := K.filter (fun e => decide (Foil.branch T u e))
  have g (e) : e ∈ L ↔ Foil.branch T u e := by simp [L,all e]
  have pool := w.pool a c (nd.filter _) all g
  have eq : member L = Foil.branch T u := funext fun e => propext (g e)
  exact ⟨L,s,g,pool,by rw [eq]; exact w.span,b⟩

namespace FromInput
open Wheel Process
variable {g : Source}

theorem tower (h : i ∈ keys (sections g)) (pos : 0 < R) :
    ∃ z, (forest g R).get i = some z ∧ z.1.length ≤ 3*(localList g i).length ∧
      ∃ (c : Component (localList g i) (DF.memory g).2) (L : List c.f.Edge),
        Tower c.f.ends c.f.rot (Wheel.label c.f) c.f.rank (name c.f) z.1 z.2 L (allDarts c.L) ∧
        Foil.Planted c.f.ends (c.f.labels c.L) (Wheel.label c.f) z.2 R z.1.length := by
  obtain ⟨z,m,l,c,a,p⟩ := forest_hit h pos
  have s := c.proof
  have non : Nonempty c.f.Edge := ⟨.inl (Classical.choice s.root)⟩
  have d := c.f.sphere s.sphere s.all s.root
  obtain ⟨L,u⟩ := from_sheet a d.vertices d.labels (c.f.labels_all s.all)
    (c.f.cubic s.sphere.labels) (Naming.has_dart d.connected non) p
  exact ⟨z,m,l,c,L,u,p⟩

end FromInput

end Reach.Bracket
