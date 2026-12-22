module
public import Reach.Joining

@[expose] public section

/-! Change one component in place. Unchanged groups are kept as
they were. Interrupted corners cost two endpoint marks each. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}

structure Replace (G H : List (Group n V E)) (g h : Group n V E) : Prop where
  old : g ∈ G
  new : h ∈ H
  gone : ∀ i, i ∈ G → i ∉ H → i = g
  added : ∀ i, i ∈ H → i ∉ G → i = h

structure ShiftOrder (c d : Component n) (u : c.ports → d.ports)
    (turn : Signal c.ports) (S : PredV c.ports) (R : PredV Nat) : Prop where
  labels : ∀ x, c.a x = d.a (u x)
  onto : ∀ y, ∃ x, u x = y
  mate : ∀ x, u (twin x) = twin (u x)
  flags : ∀ x, ¬R (c.a x) → c.M x = d.M (u x) ∧ c.M (twin x) = d.M (u (twin x))
  pair : ∀ x, turn x = turn (twin x)
  after : ∀ x, ¬S x →
    turn x = turn (c.f.r x) ∧ neighbors d.f.r (turn x) (u x) (u (c.f.r x))

theorem ShiftOrder.edit {u : c.ports → d.ports} {turn S}
    (q : ShiftOrder c d u turn S R) : changesAt c d (Ports.affected c.f c.a S R) := by
  have splice : Splice c.f d.f c.M d.M c.a d.a (Ports.affected c.f c.a S R) turn := by
    apply Splice.byCuts (fun x _ _ => q.pair x)
    · intro x y e z
      obtain rfl := d.inject (e.symm.trans (q.labels x))
      rw [← q.mate]
      exact ⟨q.labels _,q.flags _ z⟩
    intro x z
    exact ⟨(q.after x z).1,fun _ => ⟨_,_,q.labels _,q.labels _,(q.after x z).2⟩⟩
  exact ⟨turn,splice.edit c.inject d.inject⟩

theorem Replace.local_change (z : Replace G H g h) (a : clean G) (b : clean H)
    (m : changesAt g.c h.c D) (l : ∀ x, ∃ y, g.c.a x = h.c.a y)
    (r : ∀ y, ∃ x, h.c.a y = g.c.a x) : OrderedEdit G H D := by
  constructor
  · apply extend_change a b
    intro c s u d t v
    rw [z.gone _ s u,z.added _ t v]
    exact m
  · apply extend_coverage
    intro c s u
    rw [z.gone _ s u]
    exact fun x _ => ⟨_,z.new,l x⟩
  apply extend_coverage
  intro d t v
  rw [z.added _ t v]
  exact fun y _ => ⟨_,z.old,r y⟩

variable {g' h' : Group n (Place n) (Label n)}

theorem reorder (z : Replace a.groups b.groups g' h') {u : g'.c.ports → h'.c.ports}
    {turn S} (t : ShiftOrder g'.c h'.c u turn S R) (l : Budget S i)
    (r : Budget R k) : deltaCost a b (k+2*i+1) := by
  have d := z.local_change a.disjoint b.disjoint t.edit
    (fun _ => ⟨_,t.labels _⟩) (by
      intro y; obtain ⟨x,rfl⟩ := t.onto y; exact ⟨_,(t.labels x).symm⟩)
  have upper := fresh_count (G:=a.groups) (F:=[h']) b.disjoint
    (fun _ m n => List.mem_singleton.mpr (z.added _ m n))
  exact ⟨_,d,(mark_cost _ _ l r).sub (Nat.le_succ _) (fun _ v => v),
    Nat.le_trans upper (Nat.le_add_left _ _)⟩

theorem direction_change (z : Replace a.groups b.groups g' h')
    (u : g'.c.ports → h'.c.ports) (e : g'.c.E)
    (labels : ∀ x, g'.c.a x = h'.c.a (u x)) (onto : ∀ y, ∃ x, u x = y)
    (mate : ∀ x, u (twin x) = twin (u x))
    (flags : ∀ x, x.1 ≠ e → g'.c.M x = h'.c.M (u x))
    (same : ∀ x, h'.c.f.r (u x) = u (g'.c.f.r x)) : deltaCost a b 3 := by
  let R (v) := ∃ j, g'.c.a (e,j) = v
  have t : Budget R 2 := by
    refine ⟨[g'.c.a (e,false),g'.c.a (e,true)],Nat.le_refl _,?_⟩
    rintro _ ⟨j,rfl⟩; cases j <;> simp
  have q : ShiftOrder g'.c h'.c u (fun _ => false) (fun _ => False) R := by
    refine ⟨labels,onto,mate,?_,fun _ => rfl,fun x _ => ⟨rfl,same x⟩⟩
    intro x h
    have o : x.1 ≠ e := fun w => h ⟨x.2,by rw [← w]⟩
    exact ⟨flags _ o,flags _ o⟩
  exact reorder z q (i:=0) ⟨[],Nat.le_refl _,fun _ v => v.elim⟩ t

end Reach.Pairs
