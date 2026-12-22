module
public import Reach.RelaySupply

@[expose] public section

/-! Homes use the port identifier before subdivision. Repeated updates may refer to the same center. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def belongs (S T k i) (x : Nat) := decide (atId (here S T k) x = i)
def members (S T k i) (B : List Nat) := B.filter (belongs S T k i)
def hits (S T k i) (B : List Nat) := (members S T k i B).length
def homes (S T k i B) := (uniques (members S T k i B)).map center
def Legal (S T) (B : List Nat) := ∀ x ∈ B, present S T 0 x
def terminals (p : Ends V E) (v : V → Nat) (j : Dart E → Nat) (S T k i B) :=
  Promote.opened (loc p v j S T k i) (homes S T k i B)

variable {B : List Nat}

theorem mem_iff : n ∈ members S T k i B ↔ n ∈ B ∧ atId (here S T k) n = i := by
  rw [members,List.mem_filter,belongs,decide_eq_true_eq]

theorem home_iff :
    n ∈ homes S T k i B ↔ ∃ x ∈ B, atId (here S T k) x = i ∧ center x = n := by
  simp only [homes,List.mem_map,unique_mem,mem_iff]; grind

theorem home_le (S T k i B) : (homes S T k i B).length ≤ hits S T k i B := by
  rw [homes,List.length_map]; exact unique_le _

theorem leaf_homes (S T i B) : (homes S T 0 i B).length ≤ 1 := by
  rw [homes,List.length_map]
  apply Same.smaller (r:=[i]) (unique_nodup _)
  intro x m
  have t := (mem_iff.mp (unique_mem.mp m)).2
  simpa [here,atId,layer,Tree.tip_get] using t

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem vertex (h : present S T 0 n) : ∃ x, v x = n := by
  obtain ⟨x,q⟩ := g.key.mp h
  exact ⟨_,(Tower.leaf x).symm.trans q⟩

theorem home_form (h : Legal S T B) (m : n ∈ homes S T k i B) :
    ∃ x, v x ∈ B ∧ idAt v S T k x = i ∧ center (v x) = n := by
  obtain ⟨y,t,u,rfl⟩ := home_iff.mp m
  obtain ⟨x,rfl⟩ := g.vertex (h _ t)
  exact ⟨x,t,u,rfl⟩

theorem at_center (x : V) :
    areaOf p v j S T k i (center (v x)) = true ↔ idAt v S T k x = i := by
  change zone p v j (cell v S T k i) (name v j (.inl x)) = true ↔ _
  rw [at_point g.tower.table.vertex g.tower.table.name]
  exact at_cell

theorem inside (h : Legal S T B) (q : terminals p v j S T k i B n) :
    areaOf p v j S T k i n = true := by
  rcases q with q|q
  · exact Weld.front_in q
  obtain ⟨x,_,m,rfl⟩ := g.home_form h q
  exact (g.at_center x).mpr m

theorem gates (h : Legal S T B) :
    Relay.Gates (graph p v j) (areaOf p v j S T k i) (small p v j S T k i)
      (terminals p v j S T k i B) (fun x => terminals p v j S T (k-1) x.val B) := by
  refine ⟨fun _ => g.inside h,fun _ _ => g.inside h,fun _ _ e => .inl e,?_⟩
  rintro c y t (r|r)
  · exact .inl ((g.partition k i).visible r c t)
  obtain ⟨x,l,_,rfl⟩ := g.home_form h r
  exact .inr (home_iff.mpr ⟨_,l,(g.at_center x).mp t,rfl⟩)
end Base

end Reach.Rails
