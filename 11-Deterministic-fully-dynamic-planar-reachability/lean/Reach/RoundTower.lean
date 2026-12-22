module
public import Reach.RoundHeight

@[expose] public section

/-! Contraction rounds computed from the marked sheet. Every stage is certified, and sufficiently many rounds yield a single class. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def idAt (v : V → Nat) (S : Foil.Sheet) (T : Foil.Tags) (k : Nat) :=
  partId v (layer S T k)

def region (v : V → Nat) (S : Foil.Sheet) (T : Foil.Tags) (k i : Nat) (x : V) :=
  decide (idAt v S T k x = i)

variable [DecidableEq V]

structure Tower (p : Ends V E) (r : Dart E → Dart E) (u : E → Nat) (v : V → Nat)
    (j : Dart E → Nat) (S : Foil.Sheet) (T : Foil.Tags) (L : List E) (U : List V) : Prop where
  table : Foil.Table p r u v j S
  chosen : ∀ e, e ∈ L ↔ Foil.branch T u e
  pool : Pool p L U
  span : ∀ x y, Path (links p (member L)) x y
  complete : covers p

namespace Tower
variable (d : Tower p r u v j S T L U)
include d

theorem stage (k : Nat) : ∃ B, Stage p r u v j S T L B (layer S T k) k ∧ Run p L (Base V) k B := by
  induction k with
  | zero =>
    exact ⟨Base V,⟨d.table,d.chosen,d.pool.once,base _ _,initial d.table.vertex⟩,.stop _⟩
  | succ k ih =>
    obtain ⟨B,g,h⟩ := ih
    obtain ⟨m,t,b⟩ := g.tick d.complete
    exact ⟨_,b,extend_run h t⟩

theorem top (l : S.length ≤ n) (x y : V) : idAt v S T (depth n) x = idAt v S T (depth n) y := by
  obtain ⟨B,g,h⟩ := d.stage (depth n)
  have a := vanishes h d.pool (Nat.le_trans (universe_le d.table d.complete d.pool.all) l)
  exact (g.key.ids _ _).mpr (single_root a d.span x y)

omit d [DecidableEq V] in
theorem leaf (x : V) : idAt v S T 0 x = v x := by
  simp [idAt,partId,layer,atId,Tree.tip_get]

theorem coarser (t : idAt v S T k x = idAt v S T k y) :
    idAt v S T (k+1) x = idAt v S T (k+1) y := by
  simp only [idAt,layer,tick,read d.complete d.table]
  exact congrArg _ t

theorem parent (k : Nat) (x : V) :
    ∃ y, idAt v S T (k+1) x = idAt v S T k y ∧ idAt v S T (k+1) x = idAt v S T (k+1) y := by
  obtain ⟨B,s,_⟩ := d.stage k
  obtain ⟨m,a,h⟩ := s.maximal
  obtain ⟨y,t,u⟩ := Stage.next_rep a.toMatching h x
  refine ⟨y,?_,?_⟩ <;> simp only [idAt,layer,tick,read d.complete d.table]
  · exact t
  exact (s.contracts a.toMatching h _ _).mpr u

end Tower

end Reach.Bracket
