module
public import Reach.ScheduleIndex

@[expose] public section

/-! The expanded edge schedule and its seeds. The stack sees the reverse of the input adjacency lists. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def tagged (A : State) (D : Tree LR.Key) (e : Call) :=
  (priority A.2 ((D.get (pair e.1 e.2)).getD (false,0,0)),(real e.1,nextId A e.1 e.2))

noncomputable section
def queue (A : State) (E : Wave.Arcs) :=
  (E.filter (isBranch A)).map (tagged A (View.directory A E))

def schedule (A : State) (E : Wave.Arcs) :=
  ((Radix.sort (queue A E)).map Prod.snd).reverse

def start (A : State) (V : List Nat) := V.filter fun x => decide (par A x = x)

theorem schedule_length (A : State) (E : Wave.Arcs) : (schedule A E).length ≤ E.length := by
  rw [schedule,List.length_reverse,List.length_map,(Radix.sort_perm _).length_eq,
    queue,List.length_map]
  exact List.length_filter_le ..

theorem start_length (A : State) (V : List Nat) : (start A V).length ≤ V.length :=
  List.length_filter_le ..

namespace View
variable (g : View A E)
include g

theorem queued (z : Nat × Call) :
    z ∈ Radix.sort (queue A E) ↔ ∃ a : Branch A E, (priority A.2 (g.layout.weight a),arc a) = z := by
  have eq (a : Branch A E) : tagged A (directory A E) a.val =
      (priority A.2 (g.layout.weight a),arc a) := by
    unfold tagged
    rw [show pair a.val.1 a.val.2 = pair (src a) (dst a) from rfl,g.key_found]; rfl
  rw [Radix.sort_mem,queue,List.mem_map]
  exact ⟨fun ⟨x,h,m⟩ => ⟨⟨x,g.branch_iff.mp h⟩,(eq _).symm.trans m⟩,
    fun ⟨a,p⟩ => ⟨a.val,g.branch_iff.mpr a.property,(eq a).trans p⟩⟩

theorem scheduled (z : Call) : z ∈ schedule A E ↔ ∃ a : Branch A E, arc a = z := by
  rw [schedule,List.mem_reverse,List.mem_map]
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨a,rfl⟩ := (g.queued u).mp m
    exact ⟨a,rfl⟩
  exact fun ⟨a,e⟩ => ⟨_,(g.queued _).mpr ⟨a,rfl⟩,e⟩

def Order (g : View A E) (i j : Call) :=
  ∀ a b : Branch A E, target a = i.2 → target b = j.2 → LR.Le (g.layout.weight a) (g.layout.weight b)

theorem in_order : (schedule A E).reverse.Pairwise g.Order := by
  rw [schedule,List.reverse_reverse,List.pairwise_map]
  apply (Radix.sorted _).imp_of_mem
  intro i j hi hj l a b ha hb
  obtain ⟨c,rfl⟩ := (g.queued i).mp hi
  obtain ⟨d,rfl⟩ := (g.queued j).mp hj
  rw [g.target_inj (b:=c) ha,g.target_inj (b:=d) hb]
  exact priority_le (g.key_cap _) (g.key_cap _) l

theorem requested (x : Nat) : (next (schedule A E) x).Pairwise g.Order := by
  rw [next,bucket_group,outgoing,requests,←List.map_reverse,←List.filter_reverse,
    List.pairwise_map,List.pairwise_map]
  exact g.in_order.filter _

end View
end

end Reach.DF
