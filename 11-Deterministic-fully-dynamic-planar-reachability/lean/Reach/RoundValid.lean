module
public import Reach.ShortRounds

@[expose] public section

/-! All stored values of every layer fit the original word bound. No accumulated pairing depth along the hierarchy. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

open Word
variable {b : Nat} {s : Foil.Sheet} {a : Foil.Row}

theorem valid_at (l : 1 < b) (z : valid b (put N)) (t : valid b (put i)) :
    valid b (put (atId N i)) := by
  rw [atId]
  cases h : N.get i with
  | none => exact t
  | some x => exact (valid_opt l).mp (Tree.valid_get z i) _ h

theorem valid_push (l : 1 < b) (z : valid b (put N)) (t : valid b (put a)) :
    valid b (put (push N a)) :=
  ⟨valid_at l z t.2.2.2.1,valid_at l z t.2.2.2.2.1,t.2.2.2.2.2⟩

theorem valid_jobs (T : Foil.Tags) (l : 1 < b) (z : valid b (put N)) (q : valid b (put s)) :
    valid b (put (jobs (arcs s T N))) := by
  apply (valid_list l).mpr
  intro w h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨d,t,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
  have g := valid_push l z ((valid_list l).mp q d (List.mem_filter.mp t).1)
  exact ⟨g.1,g.2.1⟩

theorem valid_tick (T : Foil.Tags) (l : 1 < b) (q : valid b (put s)) (z : valid b (put N)) :
    valid b (put (tick s T N)) := by
  have g : valid b (put (parents (arcs s T N))) :=
    copies_offer.fold l (Tree.valid_tip l) (valid_jobs T l z q)
  apply Tree.copies_save.fold l (Tree.valid_tip l)
  apply (valid_list l).mpr
  intro x h
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
  have v : valid b (put (Foil.out a).1) := ((valid_list l).mp q _ m).2.2.2.1
  exact ⟨v,valid_at l g (valid_at l z v)⟩

def layer (S : Foil.Sheet) (T : Foil.Tags) : Nat → Tree Nat
  | 0 => .tip
  | i+1 => tick S T (layer S T i)

theorem valid_layer (T : Foil.Tags) (l : 1 < b) (q : valid b (put s)) (i : Nat) :
    valid b (put (layer s T i)) := by
  induction i with
  | zero => exact Tree.valid_tip l
  | succ i ih => exact valid_tick T l q ih

end Reach.Bracket
