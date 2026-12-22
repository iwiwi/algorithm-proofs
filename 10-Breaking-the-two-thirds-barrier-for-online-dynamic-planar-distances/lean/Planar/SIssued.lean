module
public import Planar.SReportRows

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {p : ∀ i, (d i).Row → Prop} {j : ∀ i, (d i).C.I} {s : ∀ i, (d i).V}
  {x : ∀ i, (d i).Row} {v : ∀ i, (d i).C.V (j i)}

structure Depot (G : Ctx I) (d : I → Deck) : Prop where
  rows : G.Inventory d
  ceiling : G.Idx (fun i => (d i).ceiling)
  layout : G.Fast (fun i => (d i).layout)

structure Issued (G : Ctx I) (d : I → Deck) (p : ∀ i, (d i).Row → Prop)
    (s : ∀ i, (d i).V) : Prop where
  depot : G.Depot d
  flag : G.Badges d p
  price : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (d (f j)).Row⦄, Access G H f →
    H.RowID (fun j => d (f j)) x → (∀ j, p (f j) (x j)) →
    H.Idx (fun j => (d (f j)).b.cost (s (f j)) ((d (f j)).atV (x j)))

theorem Depot.pull (a : G.Depot d) (h : Access G H f) :
    H.Depot (fun j => d (f j)) :=
  ⟨a.rows.pull h,a.ceiling.pull h,a.layout.pull h⟩

theorem Issued.pull (a : G.Issued d p s) (h : Access G H f) :
    H.Issued (fun j => d (f j)) (fun j => p (f j)) (fun j => s (f j)) :=
  ⟨a.depot.pull h,a.flag.pull h,fun ⦃_ _ _ _⦄ r => a.price (h.comp r)⟩

theorem Depot.family (a : G.Depot d) : G.Family d := a.rows.family
theorem Issued.family (a : G.Issued d p s) : G.Family d := a.depot.family

theorem Depot.binder (a : G.Depot d) (h : G.Tag d j) :
    G.Binder (fun i => (d i).child (j i)) :=
  ⟨a.family.printed h,(a.layout.get h).same
    (fun i => sparse.entry (d i).inj ((d i).on_list _) _)⟩

theorem Tag.slot (a : G.Tag d j) (h : ∀ i, ((d i).C.child (j i)).active (v i))
    (k : G.InPane (fun i => (d i).child (j i)) v) :
    G.RowID d (fun i => ⟨j i,v i,h i⟩) :=
  (Idx.coupled a k).same (fun i => ((d i).key_at (j i) ⟨_,h i⟩).symm)

theorem Issued.active (a : G.Issued d p s) (t : G.Tag d j) :
    G.Active (fun i => (d i).child (j i)) (fun i => (d i).claim (p i) (j i)) := by
  intro J H f v h m k
  have z := Tag.slot (d:=fun l => d (f l)) (j:=fun l => j (f l))
    (v:=v) (Idx.pull t h) m k
  exact (a.flag (x:=fun l => ⟨_,_,m l⟩) h z).same
    (fun l => ((d _).claim_iff _ _ ⟨v l,m l⟩).symm)

theorem Issued.rent (a : G.Issued d p s) (t : G.Tag d j)
    (h : ∀ i, ((d i).C.child (j i)).active (v i))
    (k : G.InPane (fun i => (d i).child (j i)) v) :
    G.Idx (fun i => (d i).rent (p i) (s i) (j i) (v i)) := by
  have b := a.active t (v:=v) (Access.refl G) h k
  refine ⟨b.sides ?_ ?_,a.depot.ceiling.2.mono ?_⟩
  · have r := Access.use G
      (Subtype.val : {i // (d i).claim (p i) (j i) (v i)} → I)
    have m := a.price (x:=fun i : {i // (d i).claim (p i) (j i) (v i)} => ⟨j i.val,v i.val,h i.val⟩) r
      (Idx.pull (t.slot (v:=v) h k) r) (fun i => ((d _).claim_iff _ _ ⟨_,h _⟩).mp i.property)
    refine m.1.same ?_
    intro i;dsimp only;rw [Deck.rent,ite_eq_left i.property];rfl
  · refine (Idx.const _ 0).1.same ?_
    intro i;dsimp only;rw [Deck.rent,ite_eq_right i.property]
  · intro i;unfold Deck.rent;split
    · exact (d i).b.maxPrice _ (d i).bd _ _
    exact Nat.zero_le _

theorem Issued.garden (a : G.Issued d p s) (t : G.Tag d j) :
    G.Garden (fun i => (d i).child (j i)) (fun i => (d i).rent (p i) (s i) (j i)) :=
  ⟨a.depot.binder t,fun ⦃_ _ f v⦄ h => (a.pull h).rent (j:=fun l => j (f l))
    (v:=v) (Idx.pull t h)⟩

theorem Issued.plot (a : G.Issued d p s) (t : G.Tag d j) :
    G.Paid (fun i => (d i).plot (p i) (s i) (j i)) (fun i => ((d i).a (j i)).marks.length) :=
  (a.garden t).grow (a.active t)

theorem Issued.farm (a : G.Issued d p s) :
    G.Paid (fun i => (d i).farm (p i) (s i)) (fun i => (d i).area) := by
  let r := a.family.all
  have f := (a.pull r.access).plot (j:=Item.x (A:=fun i => (d i).C.I) (L:=fun i => (d i).children)) r.code
  have u := r.build (fun i => (d i).plot (p i) (s i)) (fun i j => ((d i).a j).marks.length) f
  exact u.le (fun i => Nat.le_of_eq (d i).total_rows)

theorem Depot.plot (_a : G.Depot d) (t : G.Tag d j)
    (l : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Fast (fun i => (d i).plot (p i) (s i) (j i)) :=
  (l.get t).same (fun i => sparse.entry (d i).inj ((d i).on_list _) _)

theorem Issued.directAt (a : G.Issued d p s) (l : G.Fast (fun i => (d i).farm (p i) (s i)))
    (k : G.RowID d x) :
    G.Idx (fun i => (d i).direct (p i) (s i) (x i)) := by
  have t := a.depot.rows.tag (x:=x) k
  have v := (a.depot.rows.point (x:=x) k).same (fun i => ((d i).names (x i).1 (x i).2.val).symm)
  have g := a.garden (j:=fun i => (x i).1) t
  have b := a.depot.plot (j:=fun i => (x i).1) (s:=s) (p:=p) t l
  unfold Deck.plot at b
  have z := @Garden.cheapest I G (fun i => (d i).child (x i).1)
    (fun i => (d i).rent (p i) (s i) (x i).1) (fun i => (d i).claim (p i) (x i).1)
    (fun i => (d i).ceiling) (fun i => (x i).2.val) g b a.depot.ceiling v
  exact z.same fun i => ((d i).direct_eq (p i) (s i) (x i)).symm

theorem Issued.direct (a : G.Issued d p s) (l : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Values (A:=fun i => (d i).Row) (fun i => (d i).rows)
      (fun i => (d i).direct (p i) (s i)) :=
  fun ⦃_ _ _ x⦄ h k => (a.pull h).directAt (x:=x) (l.pull h) k

end Planar.SCPU.Ctx
