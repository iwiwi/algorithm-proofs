module
public import Reach.RailFullRun

@[expose] public section

/-! A finite list of changed port identifiers selects all candidate stations. The identifiers are read through the actual layer tables. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

variable {B C P : List Nat} {g : Flux.Signal Nat}

def impact (S T k) (P : List Nat) := P.map (atId (here S T k))

theorem hit_id {x : Nat} (h : x ∈ P) : atId (here S T k) x ∈ impact S T k P :=
  List.mem_map.mpr ⟨_,h,rfl⟩

theorem Ready.lift (q : Ready S T R) (m : present S T 0 n) (k) :
    present S T k (atId (here S T k) n) := by
  let w := Classical.choice q
  obtain ⟨x,rfl⟩ := w.g.vertex m
  exact w.g.key.mpr ⟨x,rfl⟩

theorem Ready.impact_live (q : Ready S T R) (u : Legal S T P) (m : i ∈ impact S T k P) :
    present S T k i := by
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact q.lift (u _ h) k

theorem Ready.above (q : Ready S T R) (m : present S T 0 n)
    (l : atId (here S T (k-1)) n ∈ children S T k i) : atId (here S T k) n = i := by
  let w := Classical.choice q
  obtain ⟨x,rfl⟩ := w.g.vertex m
  exact w.g.dependency (x:=x) (child_dep l) rfl

theorem Ready.avoids (q : Ready S T R) (u : Legal S T P) (m : n ∈ children S T k i)
    (h : i ∉ impact S T k P) : n ∉ impact S T (k-1) P := by
  intro e
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp e
  exact h (List.mem_map.mpr ⟨_,t,q.above (u _ t) m⟩)

def changeAt (P : List Nat) (S : Foil.Sheet) (f g : Flux.Signal Nat) :=
  ∀ t ∈ S, (Foil.out t).1 ∉ P →
    f (pair 0 t.1) = g (pair 0 t.1) ∧
    f (pair 1 t.1) = g (pair 1 t.1) ∧
    f (pair 2 t.1) = g (pair 2 t.1)

structure Change (S : Foil.Sheet) (T : Foil.Tags) (f g : Flux.Signal Nat)
    (B C P : List Nat) : Prop where
  old : Legal S T B
  ports : Legal S T P
  more : ∃ H, H ⊆ P ∧ C = H ++ B
  edits : changeAt P S f g

namespace Change
variable (e : Change S T f g B C P)
include e

theorem new : Legal S T C := by
  obtain ⟨H,l,rfl⟩ := e.more
  intro x t
  exact (List.mem_append.mp t).elim (fun m => e.ports _ (l m)) (e.old _)

theorem sub : B ⊆ C := by
  obtain ⟨H,_,rfl⟩ := e.more
  exact List.subset_append_right ..

theorem earlier (m : light S T C a b k i) : light S T B a b k i := by
  obtain ⟨H,_,rfl⟩ := e.more
  refine ⟨m.1,m.2.imp_right (fun t => Nat.le_trans ?_ t)⟩
  simp [hits,members]

theorem same_homes (h : i ∉ impact S T k P) : homes S T k i C = homes S T k i B := by
  obtain ⟨H,t,rfl⟩ := e.more
  have m : members S T k i H = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x z
    obtain ⟨l,r⟩ := mem_iff.mp z
    exact h (List.mem_map.mpr ⟨_,t l,r⟩)
  simp [homes,show members S T k i (H++B) = members S T k i B by
    rw [members,List.filter_append,←members,m,List.nil_append]; rfl]
end Change

end
end Reach.Rails
