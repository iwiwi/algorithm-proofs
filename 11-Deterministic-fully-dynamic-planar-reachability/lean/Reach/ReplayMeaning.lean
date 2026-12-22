module
public import Reach.ReplayFold

@[expose] public section

/-! At every node the alternate hub representation supports the same signed recompression proof and the same promoted terminal relation. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Rails Alg Bracket
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b d : Nat}
  {B C P : List Nat} {f g : Flux.Signal Nat} {Z : Overlay}
open Flux Thirds Tape
variable {V E F : Type} {p : Flux.Ends V E} {d' : Flux.Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {D : PredV (Dart (Rail E))} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {world : Base p d' r u v j S T L H U W}

theorem meaning (w : Base p d' r u v j S T L H U W)
    (s : present S T k i) (m : Weld.Enabled (dart j) D f) (l : Legal S T B) :
    summary p v j u D S T k i (entry S T f B k i).1 ∧
    Relay.relation (entry S T f B k i) =
      clip (ground p v j D S T k i) (terminals p v j S T k i B) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    let q := entry S T f B (k-1)
    have h := w.repair (Q:=fun x => (q x).1) s m
      (fun _ c => (ih _ (child_lt c) (w.dep_key (child_dep c))).1)
    have a : Promote.SamePaths (ground p v j D S T k i) (auxGraph S T f k i q)
        (terminals p v j S T k i B) :=
      Relay.supply (w.partition k i) (zones _ _ _ _) (w.gates l)
        (gathers S T k i q) (w.active_ok m)
        (fun c => (ih _ (child_lt c.property) (w.dep_key (child_dep c.property))).2)
    have t := Promote.supplement_ok (w.vision s D) a
    rw [←plain_eq (u:=u)] at t
    rw [entry_eq,combine]
    refine ⟨shrink_ok h.holds,?_⟩
    rw [←plain_eq (u:=u)]
    apply Relay.exact_entry (shrink_ok h.holds)
    unfold Promote.Additional
    rw [compact_exact]
    exact t

end Reach.Replay
