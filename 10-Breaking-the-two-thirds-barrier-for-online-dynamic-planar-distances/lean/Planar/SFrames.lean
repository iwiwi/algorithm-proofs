module
public import Planar.SEquipped

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {W : Nat} {t : I → Tile W}
    {a : ∀ i, Epoch (t i)} {w : ∀ i, (t i).Weight} {e : ∀ i, (t i).D}

structure Framed (G : Ctx I) {W} {t : I → Tile W} (a : ∀ i, Epoch (t i)) : Prop where
  tile : G.Equipped t
  data : G.Fast (fun i => (a i).frames)

theorem Framed.pull (u : G.Framed a) (h : Access G H f) :
    H.Framed (t:=fun i => t (f i)) (fun i => a (f i)) :=
  ⟨u.tile.pull h,u.data.pull h⟩

theorem Framed.upper (u : G.Framed a) :
    G.Base (s:=fun i => (t i).s) (fun i => (t i).ladder) (fun i => (t i).z) (fun i => (a i).hi) :=
  u.tile.base (w:=fun i => (a i).hi) (fun i => (a i).legal) u.data.left.left

theorem Framed.lower (u : G.Framed a) :
    G.Base (s:=fun i => (t i).s) (fun i => (t i).ladder) (fun i => (t i).z) (fun i => (a i).w) :=
  u.tile.base (w:=fun i => (a i).w) (fun i => (a i).valid) u.data.left.right

theorem Framed.zone (u : G.Framed a) :
    G.Sector (fun i => (a i).d) :=
  u.tile.sector (w:=fun i => (a i).hi) (fun i => (a i).legal) u.data.left.left

theorem Framed.age (u : G.Framed a) : G.Idx (fun i => (a i).L.length) :=
  ⟨u.data.right.left,(u.tile.z.2.pow 2).mono (fun i => Nat.le_of_lt (a i).short)⟩

theorem Framed.transit (u : G.Framed a) :
    G.Transit (fun i => (a i).overlay) := by
  refine ⟨u.zone,u.lower.openMap,⟨u.tile.scene.survey.name,u.tile.scene.marks⟩,
    ⟨u.tile.scene.darts.name,u.data.right.right⟩,?_⟩
  intro J H f e h v
  exact (u.tile.pull h).info (e:=e) (w:=fun l => (a (f l)).w) (u.lower.tariffs.pull h) v

theorem Framed.write (u : G.Framed a) {v : I → Nat}
    (s : G.Paid (fun i => (a i).d.store (a i).p) v)
    (l : ∀ i, (t i).z^14 ≤ v i) :
    G.Paid (fun i => (a i).save) v :=
  (u.data.paid _).pair (s.pair (u.transit.data.le l))

structure Saved (G : Ctx I) {W} {t : I → Tile W} (a : ∀ i, Epoch (t i)) : Prop where
  tile : G.Equipped t
  data : G.Fast (fun i => (a i).save)

theorem Saved.pull (u : G.Saved a) (h : Access G H f) :
    H.Saved (t:=fun i => t (f i)) (fun i => a (f i)) :=
  ⟨u.tile.pull h,u.data.pull h⟩

theorem Saved.frames (u : G.Saved a) : G.Framed a := ⟨u.tile,u.data.left⟩
theorem Saved.privateData (u : G.Saved a) :
    G.Archive (fun i => (a i).d) (fun i => (a i).p) :=
  ⟨u.frames.zone,u.data.right.left⟩

theorem Saved.both (u : G.Saved a) :
    G.Combined (fun i => (a i).overlay) (fun i => (a i).p) :=
  ⟨u.frames.transit,u.data.right.left,u.data.right.right⟩

theorem Saved.service (u : G.Saved a) :
    G.Service (fun i => (t i).s) W (fun i => (a i).w) (fun i => (t i).z^9) :=
  ⟨u.tile.scene,u.tile.scene.window (w:=fun i => (a i).w) u.both.lookup,u.frames.lower.expose⟩

theorem Equipped.first (u : G.Equipped t) (l : ∀ i, (t i).legal (w i))
    (r : G.Fast (fun i => (t i).ladder.base (w i))) :
    G.Framed (t:=t) (fun i => (t i).fresh (w i) (l i)) :=
  ⟨u,(r.pair r).pair ((Idx.const _ 0).1.pair G.null)⟩

theorem Equipped.begin (u : G.Equipped t) (l : ∀ i, (t i).legal (w i))
    (r : G.Fast (fun i => (t i).ladder.base (w i))) :
    G.Paid (fun i => ((t i).fresh (w i) (l i)).save) (fun i => (t i).z^17) :=
  let y := u.first (w:=w) l r
  y.write y.zone.start (u.unit.le _ _ (by decide))

theorem Equipped.fresh (u : G.Equipped t) (s : G.Tariffs (s:=fun i => (t i).s) w) :
    G.Paid (fun i => ((t i).fresh (w i) (s.cost i)).save) (fun i => (t i).z^17) := by
  apply (u.build (w:=w) s).bind
  let K := G.extend (fun i => (t i).ladder.base (w i))
  have h : Access G K id := (Access.refl _).ext
  exact (u.pull h).begin (w:=w) s.cost K.here.right

end Planar.SCPU.Ctx
