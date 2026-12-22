module
public import Planar.SFrames

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {W : Nat} {t : I → Tile W}
    {r : ∀ i, Amend (t i)}

structure Changing (G : Ctx I) {W} {t : I → Tile W} (r : ∀ i, Amend (t i)) : Prop where
  old : G.Saved (t:=t) (fun i => (r i).a)
  dart : G.Idx (fun i => (t i).s.dart (r i).e)
  price : G.Idx (fun i => (r i).v)

theorem Changing.pull (u : G.Changing r) (h : Access G H f) :
    H.Changing (t:=fun i => t (f i)) (fun i => r (f i)) :=
  ⟨u.old.pull h,u.dart.pull h,u.price.pull h⟩

theorem Changing.tile (u : G.Changing r) : G.Equipped t := u.old.tile

theorem Changing.info (u : G.Changing r) :
    G.Idx (fun i => (r i).price) :=
  (u.old.frames.upper.tariffs.read (e:=fun i => (r i).e) (Access.refl _) u.dart).max u.price

theorem Changing.migrate (u : G.Changing r)
    (k : G.Fast (fun i => (t i).ladder.base (r i).hi)) :
    G.Migrating (fun i => (r i).update) := by
  have m := u.tile.info (w:=fun i => (r i).a.hi) (e:=fun i => (r i).e)
    u.old.frames.upper.tariffs u.dart
  have a := u.tile.sector (w:=fun i => (r i).hi) (fun i => (r i).bounded) k
  exact ⟨u.old.privateData,a,m.1,m.2.1,m.2.2,u.tile.owner (e:=fun i => (r i).e) u.dart,
    u.tile.width (e:=fun i => (r i).e) u.dart⟩

/-- Only a numerical bound is transported out of the extended context. -/
theorem Changing.size (u : G.Changing r) :
    G.Bound (fun i => (r i).update.bill) (fun i => (t i).z^15) ∧
    G.Bound (fun i => (r i).update.cost) (fun i => (t i).z^17) := by
  let K := G.extend (fun i => (t i).ladder.base (r i).hi)
  have h : Access G K id := (Access.refl _).ext
  have y := (u.pull h).migrate K.here.right
  exact ⟨y.bill,y.cost⟩

theorem Changing.bill (u : G.Changing r) :
    G.Bound (fun i => (r i).bill) (fun i => (t i).z^15) :=
  u.tile.rate.add ((Bound.self _ _).add u.size.1)

theorem Changing.work (u : G.Changing r) :
    G.Bound (fun i => (r i).work) (fun i => (t i).z^17) := by
  have b := (Bound.le _ (u.tile.unit.le 15 17 (by decide))).add u.size.2
  refine (b.add (Bound.self _ (fun i => (t i).z^17))).shrink ?_
  intro i;unfold Amend.work Amend.step;split <;> omega

theorem Changing.current (u : G.Changing r) :
    G.Paid (fun i => (t i).ladder.base (r i).w) (fun i => (t i).z^15) :=
  u.old.frames.lower.update (e:=fun i => (r i).e) u.dart u.price (fun i => (r i).legal)

theorem Changing.upper (u : G.Changing r) :
    G.Paid (fun i => (t i).ladder.base (r i).hi) (fun i => (t i).z^15) :=
  u.old.frames.upper.update (e:=fun i => (r i).e) u.dart u.info (fun i => (r i).low)

theorem Changing.frames (u : G.Changing r) (q : ∀ i, (r i).keep) :
    G.Paid (fun i => ((r i).more (q i)).frames) (fun i => (t i).z^15) :=
  (u.upper.pair u.current).pair
    ((u.old.frames.age.increment.1.pair (u.dart.1.pair u.old.frames.data.right.right)).paid _)

theorem Changing.more (u : G.Changing r) (q : ∀ i, (r i).keep) :
    G.Paid (fun i => ((r i).more (q i)).save) (fun i => (r i).step) := by
  apply ((u.frames q).le (fun _ => Nat.le_add_right ..)).bind
  let K := G.extend (fun i => ((r i).more (q i)).frames)
  have h : Access G K id := (Access.refl _).ext
  have v : K.Framed (t:=t) (fun i => (r i).more (q i)) := ⟨u.tile.pull h,K.here.right⟩
  have b := (u.pull h).migrate v.data.left.left
  exact v.write (b.store.le (fun i => Nat.add_le_add_right (u.tile.unit.le 9 15 (by decide) i) _))
    (fun i => Nat.le_trans (u.tile.unit.le 14 15 (by decide) i) (Nat.le_add_right ..))

theorem Changing.reset (u : G.Changing r) :
    G.Paid (fun i => (r i).reset.save) (fun i => (t i).z^17) := by
  apply (u.tile.unit.pad u.current (by decide : 15 ≤ 17)).bind
  let K := G.extend (fun i => (t i).ladder.base (r i).w)
  have h : Access G K id := (Access.refl _).ext
  exact (u.tile.pull h).begin (w:=fun i => (r i).w) (fun i => (r i).safe) K.here.right

theorem Changing.choose (u : G.Changing r) : G.Check (fun i => (r i).keep) :=
  Check.lt u.old.frames.age.increment (u.tile.z.pow 2)

theorem Changing.next (u : G.Changing r) :
    G.Paid (fun i => (r i).next.save) (fun i => (r i).work) := by
  apply u.choose.branch
  · have h := Access.use G (Subtype.val : {i // (r i).keep} → I)
    apply Paid.le ((u.pull h).more (fun i => i.property) |>.same ?_)
    · intro i;rw [Amend.work,ite_eq_left i.property];exact Nat.le_refl _
    · intro i;rw [(r i.val).next_more i.property]
  · have h := Access.use G (Subtype.val : {i // ¬(r i).keep} → I)
    apply Paid.le ((u.pull h).reset.same ?_)
    · intro i;rw [Amend.work,ite_eq_right i.property];exact Nat.le_refl _
    · intro i;rw [(r i.val).next_reset i.property]

end Planar.SCPU.Ctx
