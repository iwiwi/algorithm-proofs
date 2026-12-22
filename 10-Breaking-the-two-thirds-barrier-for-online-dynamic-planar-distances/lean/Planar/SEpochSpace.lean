module
public import Planar.SFootprint

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit Target
open scoped Classical
variable {D E W : Nat} {I : Type} {G : Ctx I} {a : I → Problem D E}
    {j : ∀ i, (a i).J} {t : I → Tile W} {w : ∀ i, (t i).Weight}
    {r : ∀ i, Amend (t i)}

theorem Equipped.rawStore (u : G.Equipped t) (m : G.Small (fun i => (t i).z))
    (l : ∀ i, (t i).legal (w i)) :
    G.Resident (fun i => (t i).s.raw (w i)) := by
  have v := u.scene.darts
  have q := (u.area.small (m.pow 16)).le
    (t:=fun i => (t i).s.list.length) (fun i => Nat.le_of_eq (t i).s.length)
  have k := (u.scene.fee.2.pull v.access).mono
    (b:=fun x => w x.i x.x) (fun x => l x.i x.x)
  exact Resident.sparse v.name q (fun i x => nat (w i x)) k.resident

theorem Equipped.freshStore (u : G.Equipped t) (m : G.Small (fun i => (t i).z))
    (b : G.Resident G.env) (l : ∀ i, (t i).legal (w i)) :
    G.Resident (fun i => ((t i).fresh (w i) (l i)).save) := by
  let X i := (t i).s.raw (w i)
  let K := G.extend X
  have h : Access G K id := (Access.refl _).ext
  have a := u.pull h
  have c := a.scene.tariffs (w:=w) l K.here.right
  have p := (a.fresh (w:=w) c).quick (m.pow 17)
  exact (b.pair (u.rawStore (w:=w) m l)).step p.space

theorem Equipped.stepStore (u : G.Equipped t) (m : G.Small (fun i => (t i).z))
    (b : G.Resident G.env) (r : ∀ i, Amend (t i)) :
    G.SpaceStep (fun i => (r i).a.save) (fun i => (r i).next.save) := by
  let X i := args (r i).a.save ((t i).s.dart (r i).e) (r i).v
  let K := G.extend X
  have h : Access G K id := (Access.refl _).ext
  have e := u.scene.darts.name.count (fun i => (r i).e)
  have v := u.scene.fee.2.mono (fun i => (r i).legal)
  have c : K.Changing r := ⟨⟨u.pull h,K.here.right.left⟩,⟨K.here.right.right.left,e⟩,
    ⟨K.here.right.right.right,v⟩⟩
  have p := (c.next.weaken c.work).quick (m.pow 17)
  have d := SpaceStep.refl G (fun i => (r i).a.save)
  exact ((d.right (e.resident.pair v.resident)).left b).chain p.space

theorem Modest.freshStore (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J)
    (w : ∀ i, ((a i).tile W (j i)).Weight) (l : ∀ i, ((a i).tile W (j i)).legal (w i)) :
    G.Resident (fun i => (((a i).tile W (j i)).fresh (w i) (l i)).save) := by
  let K := G.shift (fun i => (a i).ticket W (j i))
  have v : K.Modest a := b
  have u := v.tile (j:=j) q K.here
  exact u.freshStore (w:=w) b.z (b.ticket q j) l

theorem Modest.stepStore (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J)
    (r : ∀ i, Amend ((a i).tile W (j i))) :
    G.SpaceStep (fun i => (r i).a.save) (fun i => (r i).next.save) := by
  let K := G.shift (fun i => (a i).ticket W (j i))
  have v : K.Modest a := b
  have u := v.tile (j:=j) q K.here
  exact u.stepStore b.z (b.ticket q j) r

end Planar.SCPU.Ctx
