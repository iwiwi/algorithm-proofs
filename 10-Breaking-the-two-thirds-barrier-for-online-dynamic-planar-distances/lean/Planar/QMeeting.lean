module
public import Planar.QShared

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical
variable {V D F : Type} {n f h : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x y : V} {d : D} {T : A.Tree}

theorem Tree.Under.antisymm (p : T.Under x y) (q : T.Under y x) : x = y :=
  Classical.byContradiction (fun h => Nat.not_le_of_lt (p.lt h) q.le)

theorem Tree.Under.before (p : T.Under x a) (ne : x ≠ a) :
    ∃ y, y ≠ T.root ∧ T.parent y = x ∧ T.Under y a := by
  induction p with
  | self => contradiction
  | child y ny _ ih =>
    by_cases m : x = T.parent y
    · exact ⟨y,ny,m.symm,.self⟩
    · obtain ⟨z,h,s,t⟩ := ih m
      exact ⟨z,h,s,.child _ ny t⟩

def Common (δ : V → V → Nat) (a b v x : V) := Via δ v a x ∧ Via δ v b x

structure Meeting (δ : V → V → Nat) (a b v x : V) : Prop where
  common : Common δ a b v x
  first : ∀ y, Common δ a b v y → Via δ v x y

theorem Meeting.swap (p : Meeting δ a b v x) : Meeting δ b a v x :=
  ⟨And.symm p.common,fun y q => p.first y (And.symm q)⟩

namespace Distances
variable (E : A.Distances w δ)
include E

theorem positive (c : A.Canonical w) (ne : x ≠ y) : 0 < δ x y := by
  have p : ∀ z u t, Walk A.network w z u t → z ≠ u → 0 < t := by
    intro z u t h
    cases h with
    | nil => exact fun k => False.elim (k rfl)
    | cons d _ => exact fun _ => Nat.add_pos_left (c.positive d) _
  exact p _ _ _ (E x y).1 ne

theorem meeting (G : A.Sphere face n h f) (c : A.Canonical w) (a b v : V) :
    ∃ x, Meeting δ a b v x := by
  obtain ⟨T,p⟩ := E.directed G.toValid c v
  have ok : Common δ a b v v := by simp [Common,Via,E.zero]
  obtain ⟨x,u,best⟩ := G.vertices.maximum T.depth (Common δ a b v) ⟨v,ok⟩
  refine ⟨_,u,fun y h => (E.via_iff p _ _).mpr ?_⟩
  have a₁ := (E.via_iff p _ _).mp u.1
  have a₂ := (E.via_iff p _ _).mp h.1
  rcases a₂.compare a₁ with q|q
  · exact q
  · have g := q.same (Tree.Under.self (a:=T) (x:=y)) (Nat.le_antisymm q.le (best _ h))
    rw [g]
    exact .self

theorem into (dir : A.Directed w δ v T) (h : Meeting δ a b v x) (ne : x ≠ a) :
    ∃ d, A.End d = x ∧ A.Uses w δ v d a ∧ ¬ A.Uses w δ v d b := by
  obtain ⟨y,u,t,g⟩ := ((E.via_iff dir _ _).mp h.common.1).before ne
  refine ⟨T.pick y,t,(E.uses_iff dir ..).mpr ⟨T.up_pick u,by rwa [T.origin]⟩,?_⟩
  intro b'
  have l := ((E.uses_iff dir ..).mp b').2
  rw [T.origin] at l
  have both : Common δ a b v y := ⟨(E.via_iff dir ..).mpr g,(E.via_iff dir ..).mpr l⟩
  have p := (E.via_iff dir ..).mp (h.first y both)
  exact T.parent_ne u (by rwa [t])

theorem common_transfer (G : A.Sphere face n h f) (c : A.Canonical w)
    (k : key δ a b v = key δ a b t) (h : Meeting δ a b v x) : Via δ t a x := by
  by_cases ne : x = a
  · subst x; simp [Via,E.zero]
  obtain ⟨T,dir⟩ := E.directed G.toValid c v
  obtain ⟨d,rfl,u,s⟩ := E.into dir h ne
  have nz : A.stem w δ a b v d ≠ 0 := by
    rw [E.stem_taken G.toValid c (.inl u)]
    simp [light,u,s]
  exact (E.prefix_step (E.copied G c k u nz)).2

theorem transfer (G : A.Sphere face n h f) (c : A.Canonical w)
    (k : key δ a b v = key δ a b t) (h : Meeting δ a b v x) : Common δ a b t x :=
  ⟨E.common_transfer G c k h, E.common_transfer G c
    (by unfold key at k ⊢; omega) h.swap⟩

theorem equal_meeting (G : A.Sphere face n h f) (c : A.Canonical w)
    (k : key δ a b v = key δ a b t) (l : Meeting δ a b v x) (r : Meeting δ a b t y) :
    x = y := by
  have i := E.transfer G c k l
  have j := E.transfer G c k.symm r
  have u := l.first y j
  have w := r.first x i
  have d := r.common.1
  have e := l.common.1
  obtain ⟨a₁,_⟩ := i
  obtain ⟨a₂,_⟩ := j
  apply Classical.byContradiction
  intro ne
  have pos := E.positive c ne
  unfold Via at *
  omega

theorem through (dir : A.Directed w δ v T) (h : Meeting δ a b v x)
    (u : A.Uses w δ v d a) (f : ¬ A.Uses w δ v d b) :
    Via δ v (A.vertex d) x ∧ Via δ v (A.End d) x := by
  obtain ⟨up,g⟩ := (E.uses_iff dir ..).mp u
  have n : ¬ T.Under (A.vertex d) x := fun y =>
    f ((E.uses_iff dir ..).mpr ⟨up,y.trans ((E.via_iff dir ..).mp h.common.2)⟩)
  have p := ((E.via_iff dir ..).mp h.common.1).compare g
  have t := p.resolve_right n
  have ne : x ≠ A.vertex d := fun e => n (e.symm ▸ Tree.Under.self)
  have q := (t.above ne).2
  rw [Tree.parent,up.2] at q
  exact ⟨(E.via_iff dir ..).mpr t,(E.via_iff dir ..).mpr q⟩

end Distances
end Planar.QCircuit.Layout
