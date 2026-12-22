module
public import Reach.ReplayBoost

@[expose] public section

/-! Abstract recursive meaning of the evaluation cache. Each child supplies both a signed summary and a supplement covering promoted endpoints. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Rails Alg Bracket
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b d : Nat}
  {B C P : List Nat} {f g : Flux.Signal Nat} {Z : Overlay}

def combine (S T f B k i) (q : Nat → Relay.Entry) :=
  (shrink (Weld.merge (page S T k i) f (task (Rails.record S T k i) (fun x => (q x).1))),
    compact (Promote.supplement (auxGraph S T f k i q) (homes S T k i B)
      (Bay.view (page S T k i))))

def entry (S : Foil.Sheet) (T : Foil.Tags) (f : Flux.Signal Nat) (B : List Nat) :
    Nat → Nat → Relay.Entry
  | 0, i => combine S T f B 0 i (fun _ => Relay.null)
  | k+1, i => combine S T f B (k+1) i (entry S T f B k)

theorem combine_congr {q r : Nat → Relay.Entry}
    (u : active S T f k i = active S T g k i)
    (v : homes S T k i B = homes S T k i C)
    (w : ∀ x ∈ children S T k i, q x = r x) :
    combine S T f B k i q = combine S T g C k i r := by
  have e : (task (Rails.record S T k i) (fun x => (q x).1)).2 =
      (task (Rails.record S T k i) (fun x => (r x).1)).2 := by
    apply List.map_congr_left
    intro t m
    exact Prod.ext rfl (congrArg Prod.fst (w _ (reference m)))
  have p : gathered S T k i q = gathered S T k i r := List.map_congr_left w
  rw [combine,combine,Weld.merge,Weld.merge,Weld.input,Weld.input,e,
    auxGraph,auxGraph,v,p,u]
  exact Prod.ext (congrArg (fun l => shrink (Sweeps.mesh _ (Sockets.assemble l _))) u) rfl

theorem entry_eq (S T f B k i) :
    entry S T f B k i = combine S T f B k i (entry S T f B (k-1)) := by
  cases k
  · rw [entry]; exact combine_congr rfl rfl (by simp [children])
  rw [entry,Nat.add_sub_cancel]

theorem stable (e : Change S T f g B C P) (q : Ready S T R) (u : i ∉ impact S T k P) :
    entry S T f B k i = entry S T g C k i := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [entry_eq,entry_eq]
    exact combine_congr (unchanged e.edits u) (e.same_homes u).symm
      (fun _ m => ih _ (child_lt m) (q.avoids e.ports m u))

end Reach.Replay
