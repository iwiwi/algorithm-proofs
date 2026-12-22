module
public import Planar.STight

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QCircuit QCircuit.Layout QPiece RTrace

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {X : ∀ i, List (d i).V} {a b v y : ∀ i, (d i).V} {t : I → Nat}
  {P : I → Pane} {e r : Incoming d X}

def Meets (G : Ctx I) (P : I → Pane) (t : I → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃a b v : ∀ j, (P (f j)).p.V⦄,
  Access G H f → H.Idx (fun j => (P (f j)).a.v (a j)) →
    H.Idx (fun j => (P (f j)).a.v (b j)) → H.Idx (fun j => (P (f j)).a.v (v j)) →
    H.Paid (fun j => nat ((P (f j)).a.v ((P (f j)).meet (a j) (b j) (v j)))) (fun j => t (f j))

def Seeks (G : Ctx I) (d : I → Deck) (t : I → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃i : ∀ j, (d (f j)).C.I⦄, Access G H f →
    H.Idx (fun j => (d (f j)).tag (i j)) →
    H.Meets (fun j => (d (f j)).child (i j)) (fun j => t (f j))

theorem Meets.pull (u : G.Meets P t) (z : Access G H f) :
    H.Meets (fun j => P (f j)) (fun j => t (f j)) :=
  fun ⦃_ _ _ _ _ _⦄ h => u (z.comp h)

theorem Seeks.pull (u : G.Seeks d t) (z : Access G H f) :
    H.Seeks (fun j => d (f j)) (fun j => t (f j)) :=
  fun ⦃_ _ _ _⦄ h m => u (z.comp h) m

theorem Seeks.step (u : G.Seeks d t) (m : G.Named d y)
    (p : ∀ i, First (d i).b.cost ((d i).C.visible ((d i).want (X i))) (a i) (b i) (v i) (y i))
    (l : G.InHand d X a y e) (q : G.InHand d X b y r) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).b.meet (a i) (b i) (v i)))) t := by
  let s i := (e i).i = (r i).i
  have k : G.Check s := (Check.eq l.tag q.tag).same (fun i => ⟨(d i).inj _ _,congrArg _⟩)
  apply k.branch
  · have h := Access.use G (Subtype.val : Subtype s → I)
    have z := u (i:=fun j : Subtype s => (e j.val).i) h (l.tag.pull h)
    have a₁ := (q.pull h).transport (e:=fun j : Subtype s => e j.val) (fun j => j.property)
    refine (z (Access.refl _) (l.key.pull h) a₁ ((l.tip m).pull h)).same ?_
    intro j
    exact congrArg nat (((d j.val).names _ _).trans (congrArg (d j.val).b.a.v
      ((d j.val).descend _ _ _ _ (p j.val) _ _ (l.fit j.val) (q.fit j.val) j.property)))
  · exact ((Idx.use m (Subtype.val : {i // ¬s i} → I)).1.paid _).same (fun j =>
      congrArg (fun x => nat ((d j.val).b.a.v x))
        ((d j.val).apart _ _ _ _ (p j.val) _ _ (l.fit j.val) (q.fit j.val) j.property).symm)

theorem Traced.step (z : G.Traced d X t a b v) (u : G.Seeks d t)
    (m : G.Named d y)
    (p : ∀ i, First (d i).b.cost ((d i).C.visible ((d i).want (X i))) (a i) (b i) (v i) (y i)) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).b.meet (a i) (b i) (v i)))) t := by
  let k i := y i = a i ∨ y i = b i
  have w : G.Check k :=
    ((Check.eq m z.aKey).or (Check.eq m z.bKey)).same
      (fun i => or_congr ⟨(d i).b.a.inj _ _,congrArg _⟩ ⟨(d i).b.a.inj _ _,congrArg _⟩)
  apply w.branch
  · exact ((Idx.use m (Subtype.val : Subtype k → I)).1.paid _).same (fun j =>
      congrArg (fun x => nat ((d j.val).b.a.v x))
        ((d j.val).done _ _ _ _ (p j.val) j.property).symm)
  let J := {i // ¬k i}
  have h := Access.use G (Subtype.val : J → I)
  have r := z.pull h
  have v₁ : Shown (fun j : J => d j.val) (fun j => X j.val) (fun j => y j.val) :=
    fun j => (p j.val).seen
  obtain ⟨e,l,r₁⟩ := r.posts.inbound r.ready r.left v₁ (Idx.pull m h) r.sa
    (fun j t => j.property (.inl t.symm))
  obtain ⟨g,x,r₂⟩ := r.posts.inbound r.ready r.right v₁ (Idx.pull m h) r.sb
    (fun j t => j.property (.inr t.symm))
  apply (r₁.pair r₂).bind
  let K := (G.on (fun i => ¬k i)).extend (fun j => pair
    ((d j.val).badge ((d j.val).post (X j.val) (e j)))
    ((d j.val).badge ((d j.val).post (X j.val) (g j))))
  have f : Access G K (Subtype.val : J → I) := h.ext
  have fam := z.ready.route.family.pull f
  exact (u.pull f).step (Idx.pull m f) (fun j => p j.val)
    (fam.hand (e:=e) l K.here.right.left) (fam.hand (e:=g) x K.here.right.right)

theorem Traced.meet (z : G.Traced d X t a b v) (u : G.Seeks d t) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).b.meet (a i) (b i) (v i)))) t := by
  let y i := (d i).joint (X i) (a i) (b i) (v i)
  let K := G.extend (fun i => nat ((d i).b.a.v (y i)))
  have h : Access G K id := (Access.refl G).ext
  have m : K.Named d y := ⟨K.here.right,z.ready.route.family.code.count _⟩
  exact z.joint.bind ((z.pull h).step (u.pull h) m (fun i => (d i).first _ _ _ _ (z.sv i)))

theorem ReadyAt.meet (z : G.ReadyAt d X t) (u : G.Seeks d t)
    (a₁ : Shown d X a) (b₁ : Shown d X b) (v₁ : Shown d X v)
    (k : G.Named d a) (l : G.Named d b) (m : G.Named d v) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).b.meet (a i) (b i) (v i)))) t := by
  let K := G.extend (fun i => (d i).trace (X i) (a i) (b i) (v i))
  have h : Access G K id := (Access.refl G).ext
  have p : K.Traced d X t a b v :=
    ⟨z.pull h,a₁,b₁,v₁,Idx.pull k h,Idx.pull l h,Idx.pull m h,K.here.right⟩
  exact (z.trace a₁ b₁ v₁ k l m).bind (p.meet (u.pull h))

theorem Route.meet (z : G.Route d X) (p : G.ExposeEach d t) (u : G.Seeks d t)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (o : G.Count t)
    (a₁ : Shown d X a) (b₁ : Shown d X b) (v₁ : Shown d X v)
    (k : G.Named d a) (l : G.Named d b) (m : G.Named d v) :
    G.Paid (fun i => nat ((d i).b.a.v ((d i).b.meet (a i) (b i) (v i)))) t := by
  let K := G.extend (fun i => (d i).messages (X i))
  have e : Access G K id := (Access.refl G).ext
  have r : K.ReadyAt d X t := ⟨z.pull e,h,o,K.here.right⟩
  exact (z.messages p).bind (r.meet (u.pull e) a₁ b₁ v₁ (Idx.pull k e) (Idx.pull l e) (Idx.pull m e))

theorem Family.meets (z : G.Family d) (p : G.ExposeEach d t) (u : G.Seeks d t)
    (h : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) (o : G.Count t) :
    G.Meets (fun i => (d i).b) t := by
  intro J H f a b v r k l m
  have q := z.pull r
  have t : H.Route (fun j => d (f j)) (fun j => [a j,b j,v j]) :=
    ⟨q,⟨q.code,k.1.pair (l.1.pair (m.1.pair H.null))⟩,Small.const H 3⟩
  exact t.meet (a:=a) (b:=b) (v:=v) (p.pull r) (u.pull r) (h.pull r) (o.pull r)
    (fun _ => .inl List.mem_cons_self)
    (fun _ => .inl (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ => .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) k l m

end Planar.SCPU.Ctx
