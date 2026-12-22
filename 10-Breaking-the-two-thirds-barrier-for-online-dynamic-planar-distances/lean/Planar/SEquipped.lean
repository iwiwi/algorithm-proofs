module
public import Planar.SAmend

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {W : Nat} {t : I → Tile W}
    {a : ∀ i, Epoch (t i)} {w : ∀ i, (t i).Weight} {e : ∀ i, (t i).D}

structure Equipped (G : Ctx I) {W} (t : I → Tile W) : Prop where
  rooted : G.Rooted (s:=fun i => (t i).s) (fun i => (t i).ladder) (fun i => (t i).z)
  z : G.Idx (fun i => (t i).z)
  marks : G.Bound (fun i => (t i).s.p.marks) (fun i => (t i).z^8)
  area : G.Bound (fun i => (t i).s.p.h) (fun i => (t i).z^16)

theorem Equipped.pull (u : G.Equipped t) (h : Access G H f) : H.Equipped (fun i => t (f i)) :=
  ⟨u.rooted.pull h,u.z.pull h,u.marks.pull h,u.area.pull h⟩

theorem Equipped.unit (u : G.Equipped t) : G.UnitSize (fun i => (t i).z) :=
  ⟨fun i => (t i).pos,u.z.2⟩

theorem Equipped.scene (u : G.Equipped t) : G.Scene (fun i => (t i).s) W := u.rooted.scene

theorem Equipped.base (u : G.Equipped t) (l : ∀ i, (t i).legal (w i))
    (d : G.Fast (fun i => (t i).ladder.base (w i))) :
    G.Base (s:=fun i => (t i).s) (fun i => (t i).ladder) (fun i => (t i).z) w :=
  ⟨u.rooted,u.unit,l,d⟩

theorem Equipped.sector (u : G.Equipped t) (l : ∀ i, (t i).legal (w i))
    (d : G.Fast (fun i => (t i).ladder.base (w i))) :
    G.Sector (fun i => (t i).district (w i) (l i)) := by
  have b := u.base (w:=w) l d
  exact ⟨b.openMap,u.scene.survey,b.meets,u.z,u.marks,u.rooted.branch.cells⟩

theorem Equipped.limit (u : G.Equipped t) :
    G.Bound (fun i => (t i).limit) (fun i => (t i).z^17) := by
  let w : ∀ i, (t i).Weight := fun _ _ => 0
  have l : ∀ i, (t i).legal (w i) := fun _ _ => Nat.zero_le _
  let K := G.extend (fun i => (t i).ladder.base (w i))
  have h : Access G K id := (Access.refl _).ext
  have v := (u.pull h).sector (w:=w) l K.here.right
  exact v.wallet (fun i => ((t i).district (w i) (l i)).empty)

theorem Equipped.reserve (u : G.Equipped t) :
    G.Bound (fun i => (t i).z^17 + ((t i).limit+(t i).z^2)) (fun i => (t i).z^17) :=
  (Bound.self G _).add (u.limit.add (Bound.le G (u.unit.le 2 17 (by decide))))

theorem Equipped.credit (u : G.Equipped t) (a : ∀ i, Epoch (t i)) :
    G.Bound (fun i => (a i).credit) (fun i => (t i).z^17) :=
  (u.limit.add u.reserve).shrink (fun i => (a i).cap)

theorem Equipped.rate (u : G.Equipped t) :
    G.Bound (fun i => (t i).rate) (fun i => (t i).z^15) :=
  u.unit.divide (u:=2) u.reserve (fun i => (t i).rate_le)

theorem Equipped.build (u : G.Equipped t) (c : G.Tariffs (s:=fun i => (t i).s) w) :
    G.Paid (fun i => (t i).ladder.base (w i)) (fun i => (t i).z^17) :=
  u.rooted.initialize u.unit c (u.area.more (u.unit.le 16 17 (by decide)))

theorem Equipped.info (u : G.Equipped t) (c : G.Tariffs (s:=fun i => (t i).s) w)
    (m : G.Idx (fun i => (t i).s.dart (e i))) :
    G.Idx (fun i => (t i).s.a.v ((t i).s.p.A.vertex (e i))) ∧
    G.Idx (fun i => (t i).s.a.v ((t i).s.p.A.End (e i))) ∧
    G.Idx (fun i => ((t i).s.high W).weight (w i) (e i)) :=
  let q := u.scene.info (e:=e) (Access.refl _) m
  ⟨q.1,q.2.1,((c.read (e:=e) (Access.refl _) m).mul u.scene.scale).add q.2.2⟩

theorem Equipped.owner (u : G.Equipped t) (m : G.Idx (fun i => (t i).s.dart (e i))) :
    G.Idx (fun i => (t i).branch.tag ((t i).branch.owner (e i))) :=
  u.rooted.branch.links.owner (e:=e) (Access.refl _) m

theorem Equipped.width (u : G.Equipped t) (m : G.Idx (fun i => (t i).s.dart (e i))) :
    G.Bound (fun i => ((t i).branch.a ((t i).branch.owner (e i))).marks.length)
      (fun i => (t i).z^7) := by
  let j i := (t i).branch.owner (e i)
  have q := u.rooted.child (j:=j) (Access.refl _) (u.owner (e:=e) m)
  exact q.branch.marks

end Planar.SCPU.Ctx
