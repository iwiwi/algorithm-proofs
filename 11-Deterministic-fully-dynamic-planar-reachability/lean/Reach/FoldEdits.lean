module
public import Reach.TurnGlue

@[expose] public section

/-! Compose charged edits on disjoint families. The aggregate
repair can use just the endpoint drawings and the union of marks. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

theorem stillPresent.combine (l : stillPresent G H D) (v : stillPresent H A R) :
    stillPresent G A (fun x => D x ∨ R x) := by
  intro g m x clean
  obtain ⟨h,y,u,e⟩ := l g m x (fun b => clean (.inl b))
  obtain ⟨k,z,w,j⟩ := v h y u (fun b => clean (.inr (e.symm ▸ b)))
  exact ⟨_,z,_,e.trans j⟩

theorem OrderedEdit.compose (l : OrderedEdit G H D) (r : OrderedEdit H A R)
    (d : clean H) : OrderedEdit G A (fun x => D x ∨ R x) := by
  refine ⟨?_,l.stays.combine r.stays,?_⟩
  · intro g m q z
    let f (h) (a : h ∈ H) := (l.aligned g m h a).choose
    let s (h) (a : h ∈ H) := (r.aligned h a q z).choose
    have left (h) (a : h ∈ H) : Match g.c h.c D (f h a) := (l.aligned _ m h a).choose_spec
    have right (h) (a : h ∈ H) : Match h.c q.c R (s h a) := (r.aligned _ a q z).choose_spec
    obtain ⟨t,rule⟩ := choose_sign d g.c.a (fun h a x y => (f h a x ^^ s h a y))
    refine ⟨t,?_,?_⟩
    · intro e u w
      obtain ⟨h,v,y,b⟩ := l.stays _ m (g.c.f.ends e).1 (fun k => u (.inl k))
      exact uniform (left h v) e _ (right _ v).edges b t (fun x => rule x h v) u w
    intro x y eq u
    obtain ⟨h,v,w,b⟩ := l.stays _ m x (fun k => u (.inl k))
    have o := (left h v).compare _ _ b (fun k => u (.inl k))
    have c := (right h v).compare _ _ (b.symm.trans eq) (fun k => u (.inr (b.symm ▸ k)))
    rw [rule x h v w b]
    exact o.compose c h.c.inject (key_inj q.c.inject (q.c.f.simple q.c.simple)) g.c.f.orders.tail
  intro h m y v
  exact (r.before.combine l.before) h m y (fun b => v b.symm)

open Classical in
noncomputable def arriving (G H : List (Group n V E)) :=
  H.filter (fun x => decide (x ∉ G))

theorem tally_fresh (G H : List (Group n V E)) :
    introducedAll G H = (arriving G H).length := by
  classical
  unfold introducedAll arriving
  induction H with
  | nil => rfl
  | cons h H ih =>
    by_cases d : h ∈ G <;> simp [introduced,d,ih,Nat.add_comm]

theorem join_fresh (d : clean A) (G H : List (Group n V E)) :
    introducedAll G A ≤ introducedAll G H + introducedAll H A := by
  classical
  rw [tally_fresh G H,tally_fresh H A,← List.length_append]
  apply fresh_count d
  intro g h t
  apply List.mem_append.mpr
  by_cases q : g ∈ H
  · exact .inl (List.mem_filter.mpr ⟨q,decide_eq_true t⟩)
  exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true q⟩)

theorem deltaCost.fold {c : Atlas Z} (l : deltaCost a b i) (r : deltaCost b c k) :
    deltaCost a c (i+k) := by
  obtain ⟨_,x,y,z⟩ := l
  obtain ⟨_,u,v,w⟩ := r
  exact ⟨_,x.compose u b.disjoint,y.union v,
    Nat.le_trans (join_fresh c.disjoint a.groups b.groups) (Nat.add_le_add z w)⟩

end Reach.Pairs
