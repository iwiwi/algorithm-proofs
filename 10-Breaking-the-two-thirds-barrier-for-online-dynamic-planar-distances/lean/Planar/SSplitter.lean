module
public import Planar.SVote

@[expose] public section

namespace Planar.SCPU.Board
open QCircuit QCircuit.Layout QPiece
variable (b : Board) (large : 12 ≤ b.p.h)

theorem exists_dart (h : 12 ≤ b.p.h) : ∃ _ : b.p.D, True :=
  ⟨b.p.G.darts.val ⟨0,by omega⟩,trivial⟩

noncomputable def first (h : 12 ≤ b.p.h) := b.d.menu.find (fun _ => True) (b.exists_dart h)

noncomputable def trunk (h : 12 ≤ b.p.h) :=
  b.fan.breadth (fun _ => True) b.fan.everything (.inl (b.p.A.vertex (b.first h)))

noncomputable def otherTree (h : 12 ≤ b.p.h) :=
  b.fan.dual.breadth (b.trunk h).outside (b.fan.cotree (b.trunk h)) (b.p.region.base (b.first h))

noncomputable def pool := b.fan.tickets (b.p.n+b.p.holes)

noncomputable def evaluate (h : 12 ≤ b.p.h) (t : Ticket b.p.region.Tile (b.p.n+b.p.holes)) :=
  Ticket.color (b.trunk h) (b.otherTree h) t

def approved (h : 12 ≤ b.p.h) (k : Phase) (t : Ticket b.p.region.Tile (b.p.n+b.p.holes)) :=
  b.p.region.Accept b.p.G k (b.evaluate h t)

theorem findable (k : Phase) : ∃ t, b.approved large k t := by
  have a : (b.trunk large).Shallow (fun _ => True) := b.fan.shallow _ b.fan.everything _
  have u : (b.otherTree large).Within (b.trunk large).outside := b.fan.dual.fits _ (b.fan.cotree (b.trunk large)) _
  exact b.p.region.ticket_split b.p.G large k (b.trunk large) a (b.otherTree large)
    (pair (b.p.region.starSphere b.p.G) u)

noncomputable def selected (h : 12 ≤ b.p.h) (k : Phase) :=
  b.pool.find (b.approved h k) (b.findable h k)

noncomputable def split (h : 12 ≤ b.p.h) (k : Phase) : b.p.Split k :=
  let q := b.pool.ok (b.approved h k) (b.findable h k)
  ⟨b.evaluate h (b.selected h k),q.1,q.2.1,q.2.2.1,q.2.2.2⟩

end Planar.SCPU.Board

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece
variable {I : Type} {G : Ctx I} {b : I → Board} {k : I → Phase}
  (u : G.Ribbon b) (l : ∀ i, 12 ≤ (b i).p.h)

include u

theorem Ribbon.first : G.Idx (fun i => (b i).d.key ((b i).first (l i))) :=
  u.net.d.find (fun _ _ => True) (fun i => (b i).exists_dart (l i)) (Check.const _ _)

theorem Ribbon.trunk : G.TreeRead (fun i => (b i).fan) (fun i => (b i).trunk (l i)) := by
  let z (i : I) : (b i).p.region.Hub := .inl ((b i).p.A.vertex ((b i).first (l i)))
  have p : G.Idx (fun i => (b i).fan.v.key (z i)) := (u.net.vertex (u.first l)).timesTwo
  exact Network.tree (b:=fun i => (b i).fan) (r:=z) u.fan p

theorem Ribbon.otherTree :
    G.TreeRead (fun i => (b i).fan.dual) (fun i => (b i).otherTree (l i)) :=
  (u.trunk l).dual (u.base (u.first l))

theorem Ribbon.pool : G.Browse (fun i => (b i).pool) := by
  apply u.fan.tickets (u.n.add u.holes)
  apply u.fan.v.few.le
  intro i
  exact Nat.le_of_eq ((b i).hubs.card ((b i).p.region.vertices (b i).p.G)).symm

theorem Ribbon.selected (a : G.PhaseAt k) :
    G.Fast (fun i => (b i).pool.code ((b i).selected (l i) (k i))) := by
  apply u.pool.find (fun i => (b i).approved (l i) (k i)) (fun i => (b i).findable (l i) (k i))
  have h := u.pool.access
  have y := (u.n.add u.holes).2.pull h
  apply (u.pull h).accept _ (a.pull h)
  exact ((u.trunk l).pull h).color (r:=fun j : Item (fun i => (b i).pool.list) => j.x) ((u.otherTree l).pull h) y u.pool.code

theorem Ribbon.split (a : G.PhaseAt k) :
    G.Inspect (fun i => (b i).tiles) (fun i => ((b i).split (l i) (k i)).P) :=
  (u.trunk l).color (r:=fun i => (b i).selected (l i) (k i)) (u.otherTree l)
    (u.n.add u.holes).2 (u.selected l a)

end Planar.SCPU.Ctx
