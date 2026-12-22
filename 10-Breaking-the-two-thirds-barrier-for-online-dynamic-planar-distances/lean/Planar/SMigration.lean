module
public import Planar.SSector

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit Credit QPiece
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {r : I → Migration}
    {a : I → District} {j : ∀ i, (r i).a.F}

theorem Tables.wallet (b : G.Tables a) (p : ∀ i, (a i).Selection) :
    G.Bound (fun i => (a i).wallet (p i)) (fun i => (a i).z^17) := by
  have k := b.zone.faces
  have u := (b.pull k.access).shore (j:=fun l => l.x) k.idx
  have s := u.effort (fun l => p l.i l.x)
  exact (k.estimate (t:=fun i => (a i).z^17) (fun i j => ((a i).shore j).effort (p i j)) s).shrink
    (fun _ => Nat.le_add_left ..)

theorem Sector.wallet (b : G.Sector a) (p : ∀ i, (a i).Selection) :
    G.Bound (fun i => (a i).wallet (p i)) (fun i => (a i).z^17) := by
  let K := G.extend (fun i => (a i).core)
  have h : Access G K id := (Access.refl G).ext
  have v : K.Tables a := ⟨b.pull h,K.here.right⟩
  exact v.wallet p

structure Migrating (G : Ctx I) (r : I → Migration) : Prop where
  old : G.Archive (fun i => (r i).a) (fun i => (r i).p)
  area : G.Sector (fun i => (r i).fresh)
  tail : G.Idx (fun i => (r i).a.d.b.a.v ((r i).a.d.b.p.A.vertex (r i).e))
  tip : G.Idx (fun i => (r i).a.d.b.a.v ((r i).a.d.b.p.A.End (r i).e))
  weight : G.Idx (fun i => (r i).a.d.b.c.weight (r i).a.d.b.w (r i).e)
  owner : G.Tag (fun i => (r i).a.d) (fun i => (r i).owner)
  width : G.Bound (fun i => (r i).width) (fun i => (r i).a.z^7)

theorem Migrating.pull (b : G.Migrating r) (h : Access G H f) :
    H.Migrating (fun j => r (f j)) :=
  ⟨b.old.pull h,b.area.pull h,b.tail.pull h,b.tip.pull h,b.weight.pull h,
    Idx.pull b.owner h,b.width.pull h⟩

abbrev ChartAt (G : Ctx I) (r : I → Migration) (j : ∀ i, (r i).a.F) :=
  G.HoleAt (fun i => (r i).a) j

theorem Migrating.dart (b : G.Migrating r) (m : G.ChartAt r j) :
    G.DartAt (fun i => ((r i).rise (j i)).a) (fun i => (r i).e) :=
  ⟨b.old.tables.shore (j:=j) m,b.tail,b.tip,b.weight⟩

theorem Migrating.rising (b : G.Migrating r) (m : G.ChartAt r j)
    (k : G.Fast (fun i => (r i).fresh.core))
    (v : G.Fast (fun i => ((r i).rise (j i)).a.inspect (r i).e)) :
    G.Rising (fun i => (r i).rise (j i)) := by
  have u : G.Tables (fun i => (r i).fresh) := ⟨b.area,k⟩
  exact ⟨b.old.file (j:=j) m,⟨b.dart (j:=j) m,v⟩,b.old.tables.depot,u.depot,
    @Tables.shore I G (fun i => (r i).fresh) j u m,b.owner⟩

theorem Migrating.regular (b : G.Migrating r) (m : G.ChartAt r j) :
    G.Bound (fun i => ((r i).rise (j i)).regular) (fun i => (r i).a.z^15) := by
  let K := G.extend (fun i => pair (r i).fresh.core (((r i).rise (j i)).a.inspect (r i).e))
  have h : Access G K id := (Access.refl _).ext
  have t := (b.pull h).rising (j:=j) (Idx.pull m h) K.here.right.left K.here.right.right
  exact t.regular b.old.zone.cells b.width

theorem Migrating.penalty (b : G.Migrating r) (m : G.ChartAt r j) :
    G.Bound (fun i => (r i).pay (j i)) (fun i => (r i).a.z^15) :=
  (Bound.le _ (b.old.zone.unit.le 11 15 (by decide))).add
    ((b.regular (j:=j) m).add ((b.dart (j:=j) m).area.fee))

theorem Migrating.peak (b : G.Migrating r) (m : G.ChartAt r j) :
    G.Bound (fun i => (r i).price (j i)) (fun i => (r i).a.z^17) := by
  have z := b.old.zone.unit
  have s := (b.regular (j:=j) m).more (z.le _ 17 (by decide))
  have t := (b.dart (j:=j) m).area.allowance.const_mul 3
  exact (Bound.le _ (z.le 11 17 (by decide))).add ((s.add t).shrink (fun i => ((r i).rise _).peak))

theorem Migrating.bill (b : G.Migrating r) :
    G.Bound (fun i => (r i).bill) (fun i => (r i).a.z^15) := by
  have k := b.old.zone.faces
  have c := b.pull k.access
  have t := @Migrating.penalty _ _ _ (fun l => l.x) c k.idx
  exact k.estimate (t:=fun i => (r i).a.z^15) (fun i => (r i).pay) t

theorem Migrating.cost (b : G.Migrating r) :
    G.Bound (fun i => (r i).cost) (fun i => (r i).a.z^17) := by
  have k := b.old.zone.faces
  have c := b.pull k.access
  have t := @Migrating.peak _ (G.each (A:=fun i => (r i).a.F) (fun i => (r i).a.faces)) (fun l => r l.i) (fun l => l.x) c k.idx
  exact k.estimate (t:=fun i => (r i).a.z^17) (fun i => (r i).price) t

theorem Migrating.update (b : G.Migrating r) (m : G.ChartAt r j)
    (k : G.Fast (fun i => (r i).fresh.core)) :
    G.Paid (fun i => ((r i).rise (j i)).fresh.state ((r i).rise (j i)).next)
      (fun i => (r i).price (j i)) := by
  apply ((b.dart (j:=j) m).inspect.le (fun _ => Nat.le_add_right ..)).bind
  let K := G.extend (fun i => ((r i).rise (j i)).a.inspect (r i).e)
  have h : Access G K id := (Access.refl _).ext
  have t := (b.pull h).rising (j:=j) (Idx.pull m h) (k.pull h) K.here.right
  exact t.update.le (fun _ => Nat.le_add_left ..)

theorem Migrating.records (b : G.Migrating r) (k : G.Fast (fun i => (r i).fresh.core)) :
    G.Paid (fun i => (r i).fresh.records (r i).next) (fun i => (r i).cost) := by
  have u := b.old.zone.faces
  have c := b.pull u.access
  have t := @Migrating.update _ (G.each (A:=fun i => (r i).a.F) (fun i => (r i).a.faces)) (fun l => r l.i) (fun l => l.x) c u.idx (k.pull u.access)
  exact u.ro.build (fun i j => ((r i).rise j).fresh.state ((r i).rise j).next)
    (fun i => (r i).price) t

theorem Migrating.store (b : G.Migrating r) :
    G.Paid (fun i => (r i).fresh.store (r i).next) (fun i => (r i).a.z^9+(r i).cost) := by
  apply (b.area.core.le (fun _ => Nat.le_add_right ..)).bind
  let K := G.extend (fun i => (r i).fresh.core)
  have h : Access G K id := (Access.refl _).ext
  have v : K.Fast (fun i => (r i).fresh.core) := K.here.right
  exact (v.paid _).pair (((b.pull h).records v).le (fun _ => Nat.le_add_left ..))

end Planar.SCPU.Ctx
