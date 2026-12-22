module
public import Reach.WheelSource

@[expose] public section

/-! Numerical identifiers for a contraction round need agree only on the equivalence of parts. No input orientation or representative is prescribed. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def atId (N : Tree Nat) (i : Nat) := (N.get i).getD i
def partId (v : V → Nat) (N : Tree Nat) (x : V) := atId N (v x)

structure Names (v : V → Nat) (B : V → VertexTree V) (N : Tree Nat) : Prop where
  ids : ∀ x y, partId v N x = partId v N y ↔ rep B x = rep B y

theorem initial (h : Inject v) : Names v (Base V) .tip := by
  constructor; intro x y
  simp only [partId,atId,Tree.tip_get,Option.getD_none]
  change v x = v y ↔ x=y
  exact ⟨fun e => h e,congrArg v⟩

def push (N : Tree Nat) (a : Foil.Row) : Cotree.Item :=
  (atId N (Foil.out a).1,atId N (Foil.out a).2.1,(Foil.out a).2.2)

def current (T : Foil.Tags) (N : Tree Nat) (a : Foil.Row) :=
  (Foil.decision T (Foil.out a).2.2).1 && !decide ((push N a).1 = (push N a).2.1)

def arcs (S : Foil.Sheet) (T : Foil.Tags) (N : Tree Nat) :=
  (S.filter (current T N)).map (push N)
def binders (G : Cotree.Items) : Wave.Arcs := G.map fun a => (a.1,a.2.2)
def sizes (G : Cotree.Items) := batch (binders G) fun _ l => (uniques l).length
def size (D : Tree Nat) (i : Nat) := (D.get i).getD 0

variable [DecidableEq V]

structure Stage (p : Ends V E) (r : Dart E → Dart E) (u : E → Nat) (v : V → Nat)
    (j : Dart E → Nat) (S : Foil.Sheet) (T : Foil.Tags) (L : List E)
    (B : V → VertexTree V) (N : Tree Nat) (k : Nat) : Prop where
  table : Foil.Table p r u v j S
  chosen : ∀ e, e ∈ L ↔ Foil.branch T u e
  nodup : L.Nodup
  parts : Parts p L B k
  key : Names v B N

namespace Stage
variable (s : Stage p r u v j S T L B N k)
include s

theorem live_iff (a : Dart E) :
    current T N (Foil.form p r u v j a) = true ↔ a.1 ∈ live p L B := by
  rw [current,Bool.and_eq_true_iff,in_live,s.chosen]
  change _ ∧ (!decide (partId v N (site p a) = partId v N (site p (twin a)))) = true ↔ _
  rw [Bool.not_eq_true',decide_eq_false_iff_not,s.key.ids]
  obtain ⟨e,b⟩ := a
  cases b <;> simp [Foil.branch,Foil.out,Foil.form,site,twin,ne_comm]

theorem pushed (h : e ∈ live p L B) (a : joins p e x y) :
    (partId v N x,partId v N y,u e) ∈ arcs S T N := by
  obtain ⟨b,rfl,rfl,rfl⟩ := as_slot a
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨s.table.row b,(s.live_iff b).mpr h⟩,rfl⟩

theorem origin {a : Cotree.Item} (h : a ∈ arcs S T N) :
    ∃ e x y, e ∈ live p L B ∧ joins p e x y ∧ (partId v N x,partId v N y,u e) = a := by
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨t,g⟩ := List.mem_filter.mp m
  obtain ⟨b,rfl⟩ := (s.table.rows _).mp t
  exact ⟨_,_,_,(s.live_iff b).mp g,ends p b,rfl⟩

end Stage

end Reach.Bracket
