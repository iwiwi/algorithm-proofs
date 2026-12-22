module
public import Reach.RailImpact

@[expose] public section

/-! Unselected nodes agree as actual stored values. This includes chosen gauges, hidden hubs, discovery tie orders and all extra links. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

variable {B C P : List Nat} {g : Flux.Signal Nat}

theorem unchanged (d : changeAt P S f g) (h : i ∉ impact S T k P) :
    active S T f k i = active S T g k i := by
  unfold active Weld.issued
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro c m
  simp only [record,plan,List.mem_map,strips,List.mem_flatMap] at m
  obtain ⟨z,⟨t,m,q⟩,rfl⟩ := m
  obtain ⟨l,u⟩ := (in_group _).mp m
  obtain ⟨a,b,e⟩ := d _ l (fun v => h (List.mem_map.mpr ⟨_,v,u⟩))
  rcases in_pieces.mp q with ⟨_,rfl|rfl⟩|⟨_,_,_,rfl⟩
  · exact a
  · exact b
  exact e

theorem rebuild_eq (a : active S T f k i = active S T g k i)
    (b : ∀ n ∈ children S T k i, build S T f (k-1) n = build S T g (k-1) n) :
    build S T f k i = build S T g k i := by
  have h : (job S T f k i).2 = (job S T g k i).2 := by
    apply List.map_congr_left
    intro t m
    exact Prod.ext rfl (b _ (reference m))
  rw [unfold_build,unfold_build,Weld.merge,Weld.merge,Weld.input,Weld.input,h]
  exact congrArg (fun l => Sweeps.mesh _ (Sockets.assemble l _)) a

theorem same_below (a : active S T f k i = active S T g k i)
    (m : homes S T k i C = homes S T k i B)
    (b : ∀ n ∈ children S T k i, full S T f B (k-1) n = full S T g C (k-1) n) :
    full S T f B k i = full S T g C k i := by
  have u := rebuild_eq a (fun n e => (projection S T f B (k-1) n).symm.trans
    ((congrArg Prod.fst (b n e)).trans (projection ..)))
  have v : gathered S T k i (full S T f B (k-1)) = gathered S T k i (full S T g C (k-1)) :=
    List.map_congr_left b
  rw [full_eq,full_eq,u,m,feed,feed,auxGraph,auxGraph,v,a]

theorem Change.stable (e : Change S T f g B C P) (q : Ready S T R) (h : i ∉ impact S T k P) :
    full S T f B k i = full S T g C k i := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    exact same_below (unchanged e.edits h) (e.same_homes h)
      (fun _ m => ih _ (child_lt m) (q.avoids e.ports m h))

end
end Reach.Rails
