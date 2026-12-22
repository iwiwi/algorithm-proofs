module
public import Reach.RailVision

@[expose] public section

/-! Canonical resident entries pair each signed summary with the computed routes involving promoted centers. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

noncomputable section

def gathered (S T k i) (q : Nat → Relay.Entry) := (children S T k i).map q
def auxGraph (S T f k i) (q : Nat → Relay.Entry) :=
  Relay.network (active S T f k i) (gathered S T k i q)
def boosted (S T f B k i) (q : Nat → Relay.Entry) :=
  (build S T f k i,Promote.supplement (auxGraph S T f k i q) (homes S T k i B)
    (Bay.view (page S T k i)))
def full (S : Foil.Sheet) (T : Foil.Tags) (f : Signal Nat) (B : List Nat) : Nat → Nat → Relay.Entry
  | 0,i => boosted S T f B 0 i (fun _ => Relay.null)
  | k+1,i => boosted S T f B (k+1) i (full S T f B k)
def feed (S T f B k i) := auxGraph S T f k i (full S T f B (k-1))

theorem full_eq (S T f B k i) :
    full S T f B k i = (build S T f k i,Promote.supplement (feed S T f B k i)
      (homes S T k i B) (Bay.view (page S T k i))) := by
  cases k
  · simp [full,boosted,feed,auxGraph,gathered,children]
  rw [full,boosted,feed,Nat.add_sub_cancel]

theorem projection (S T f B k i) : (full S T f B k i).1 = build S T f k i :=
  congrArg Prod.fst (full_eq ..)

theorem empty_entry (S T f k i) :
    full S T f [] k i = (build S T f k i,Promote.blank) := by
  rw [full_eq]; rfl

variable {D : PredV (Dart (Rail E))} {f : Signal Nat} {B : List Nat}

def Accurate (p : Ends V E) (v : V → Nat) (j : Dart E → Nat)
    (D : PredV (Dart (Rail E))) (S T f B k i) :=
  Relay.relation (full S T f B k i) =
    clip (ground p v j D S T k i) (terminals p v j S T k i B)

theorem gathers (S T k i) (q : Nat → Relay.Entry) (e) :
    e ∈ gathered S T k i q ↔ ∃ c : Child S T k i, q c.val = e := by
  rw [gathered,List.mem_map]
  exact ⟨fun ⟨x,m,t⟩ => ⟨⟨x,m⟩,t⟩,fun ⟨c,t⟩ => ⟨_,c.property,t⟩⟩

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

omit [DecidableEq E] in
theorem same_feed (m : Weld.Enabled (dart j) D f) (l : Legal S T B)
    (previous : ∀ n ∈ children S T k i, Accurate p v j D S T f B (k-1) n) :
    Promote.SamePaths (ground p v j D S T k i) (feed S T f B k i)
      (terminals p v j S T k i B) :=
  Relay.supply (g.partition k i) (zones _ _ _ _) (g.gates l) (gathers S T k i (full S T f B (k-1))) (g.active_ok m)
    (fun c => previous c.val c.property)

theorem accurate (q : present S T k i) (m : Weld.Enabled (dart j) D f) (l : Legal S T B) :
    Accurate p v j D S T f B k i := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    have v0 := g.same_feed (k:=k) (i:=i) m l
      (fun n u => ih _ (child_lt u) (g.dep_key (child_dep u)))
    have t := Promote.supplement_ok (g.vision q D) v0
    rw [←plain_eq (u:=u)] at t
    rw [Accurate,full_eq,←plain_eq (u:=u)]
    exact Relay.exact_entry (g.done q m) t
end Base
end

end Reach.Rails
