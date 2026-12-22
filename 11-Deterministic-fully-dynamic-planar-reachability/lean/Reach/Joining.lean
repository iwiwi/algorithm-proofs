module
public import Reach.BridgeMarks

@[expose] public section

/-! Changing one logical adjacency, with any unaffected records
in common. The description is symmetric for deletion. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

structure Join (G H : List (Group n V E)) (h : Group n V E) (e : h.c.E) : Prop where
  new : h ∈ H
  only : ∀ d, d ∈ H → d ∉ G → d = h
  replaced : ∃ F : List (Group n V E), F.length ≤ 2 ∧ ∀ d, d ∈ G → d ∉ H → d ∈ F
  old : ∀ d, d ∈ G → d ∉ H → ∃ u, OneArc d.c.f h.c.f d.c.M h.c.M d.c.a h.c.a u e
  except : ∀ y : h.c.ports, y.1 ≠ e →
    ∃ d, d ∈ G ∧ ∃ x, h.c.a y = d.c.a x

namespace Join
variable {e : h.c.E} (r : Join G H h e)
include r

theorem marks (l : clean G) (u : clean H) :
    OrderedEdit G H (breakMarks G h.c e) ∧ OrderedEdit H G (breakMarks G h.c e) := by
  have prev : stillPresent G H (breakMarks G h.c e) := by
    apply extend_coverage
    intro d m q x _
    obtain ⟨t,f⟩ := r.old _ m q
    exact ⟨_,r.new,_,f.labels x⟩
  have forward : stillPresent H G (breakMarks G h.c e) := by
    apply extend_coverage
    intro d m q
    obtain rfl := (r.only d m q).symm
    exact fun y v => r.except y (fun w => v (.inl ⟨_,w,rfl⟩))
  refine ⟨⟨extend_change l u ?_,prev,forward⟩,⟨extend_change u l ?_,forward,prev⟩⟩
  · intro g m x d v z
    obtain rfl := (r.only d v z).symm
    obtain ⟨_,q⟩ := r.old g m x
    exact (breakEdits m q).1
  intro d v z g m x
  obtain rfl := (r.only d v z).symm
  obtain ⟨_,q⟩ := r.old g m x
  exact (breakEdits m q).2

theorem count (l : clean G) (u : clean H) : introducedAll G H ≤ 1 ∧ introducedAll H G ≤ 2 := by
  obtain ⟨F,d,t⟩ := r.replaced
  have c := fresh_count (G:=G) (F:=[h]) u (fun _ q z => List.mem_singleton.mpr (r.only _ q z))
  exact ⟨c,Nat.le_trans (fresh_count l t) d⟩

end Join

theorem adjacency {h : Group n (Place n) (Label n)} {e : h.c.E}
    (z : Join a.groups b.groups h e) :
    deltaCost a b 6 ∧ deltaCost b a 6 := by
  obtain ⟨p,q⟩ := z.marks a.disjoint b.disjoint
  have t := z.count a.disjoint b.disjoint
  have k := six a.disjoint h.c e
  exact ⟨⟨_,p,k,by omega⟩,⟨_,q,k,by omega⟩⟩

end Reach.Pairs
