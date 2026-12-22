module
public import Planar.SAccessKey

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

structure Board where
  p : Piece
  v : Dict p.V
  d : Dict p.D
  f : Dict p.F
  stamped : p.region.stamp = some d.key

namespace Board
variable (b : Board)
def net : Net := ⟨b.p.V,b.p.D,b.p.F,b.p.A,b.p.face,b.p.G.toValid,b.v,b.d,b.f⟩

noncomputable def ports := b.d.restrict b.p.region.port
noncomputable def holes := b.f.restrict b.p.region.hole
noncomputable def hubs := b.v.sum b.holes
noncomputable def tiles := (b.f.restrict (Neg b.p.region.hole)).sum b.ports

abbrev Raw := b.p.D ⊕ (b.p.region.Port ⊕ b.p.region.Port)

def expand : b.Raw → b.p.region.Ray
  | .inl d => .edge d
  | .inr (.inl p) => .up p
  | .inr (.inr p) => .down p

def shrink : b.p.region.Ray → b.Raw
  | .edge d => .inl d
  | .up p => .inr (.inl p)
  | .down p => .inr (.inr p)

theorem expand_shrink (e) : b.expand (b.shrink e) = e := by cases e <;> rfl
theorem shrink_expand (e) : b.shrink (b.expand e) = e := by rcases e with _|(_|_) <;> rfl

noncomputable def rays : Dict b.p.region.Ray :=
  (b.d.sum (b.ports.sum b.ports)).transfer b.expand b.shrink b.expand_shrink b.shrink_expand

noncomputable def fan : Net :=
  ⟨_,_,_,b.p.region.fan,b.p.region.tile,b.p.region.valid,b.hubs,b.rays,b.tiles⟩

theorem base_key (d) : b.tiles.key (b.p.region.base d) =
    if b.p.region.port d then 2*b.d.key d+1 else 2*b.f.key (b.p.face d) := by
  rw [Region.base];split <;> rfl

theorem entry_key (d) : b.rays.key (b.p.region.entry d) =
    if b.p.region.port d then 2*(2*b.d.key d)+1 else 2*b.d.key d := by
  rw [Region.entry];split <;> rfl

theorem delegate (x y) (onFace : b.p.face y = x)
    (least : ∀ z, b.p.face z = x → b.d.key y ≤ b.d.key z) : y = b.p.region.delegate x :=
  b.d.inj _ _ (Nat.le_antisymm (least _ (b.p.region.delegate_on _))
    (b.p.region.delegate_le b.stamped _ _ onFace))

end Board

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Board}
    {e : ∀ i, (b i).p.D} {x : ∀ i, (b i).p.F}

structure Ribbon (G : Ctx I) (b : I → Board) : Prop where
  net : G.Network (fun i => (b i).net)
  hole : G.Inspect (fun i => (b i).f) (fun i => (b i).p.region.hole)

theorem Ribbon.pull (u : G.Ribbon b) (h : Access G H f) : H.Ribbon (fun j => b (f j)) :=
  ⟨u.net.pull h,u.hole.pull h⟩

theorem Ribbon.port (u : G.Ribbon b) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).p.region.port) :=
  fun ⦃_ _ _ _⦄ h m => u.hole h ((u.net.pull h).face m)

theorem Ribbon.pre (u : G.Ribbon b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).d.key ((b i).p.region.pre (e i))) := by
  have a := u.net.d.access
  exact u.net.d.one (fun i d => (b i).p.A.next d = e i) (fun i => (b i).p.region.pre (e i))
    (fun i => (b i).p.region.inv.right _)
    (fun i d t => (b i).p.region.inv.one _ _ (t.trans ((b i).p.region.inv.right _).symm))
    ((u.net.d.pull a).eq ((u.net.pull a).next u.net.d.idx) (m.pull a))

theorem Ribbon.delegate (u : G.Ribbon b) (m : G.Idx (fun i => (b i).f.key (x i))) :
    G.Idx (fun i => (b i).d.key ((b i).p.region.delegate (x i))) := by
  let p i d := (b i).p.face d = x i ∧
    ∀ z, (b i).p.face z = x i → (b i).d.key d ≤ (b i).d.key z
  apply u.net.d.one p (fun i => (b i).p.region.delegate (x i))
    (fun i => ⟨(b i).p.region.delegate_on _,(b i).p.region.delegate_le (b i).stamped _⟩)
    (fun i _ q => (b i).delegate _ _ q.1 q.2)
  have a := u.net.d.access
  have w := u.net.pull a
  refine (w.f.eq (w.face u.net.d.idx) (m.pull a)).and (w.d.all _ ?_)
  have h := a.comp w.d.access
  have y := u.net.pull h
  exact (y.f.eq (y.face w.d.idx) (m.pull h)).imp
    (Check.le (u.net.d.idx.pull w.d.access) w.d.idx)

theorem Ribbon.base (u : G.Ribbon b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).tiles.key ((b i).p.region.base (e i))) :=
  ((u.port.run m).choose m.timesTwoPlus (u.net.face m).timesTwo).same
    (fun i => ((b i).base_key _).symm)

theorem Ribbon.entry (u : G.Ribbon b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).rays.key ((b i).p.region.entry (e i))) :=
  ((u.port.run m).choose m.timesTwo.timesTwoPlus m.timesTwo).same
    (fun i => ((b i).entry_key _).symm)

theorem Ribbon.hubs (u : G.Ribbon b) : G.Enum (fun i => (b i).hubs) :=
  u.net.v.sum (u.net.f.restrict u.hole)
theorem Ribbon.ports (u : G.Ribbon b) : G.Enum (fun i => (b i).ports) :=
  u.net.d.restrict u.port
theorem Ribbon.tiles (u : G.Ribbon b) : G.Enum (fun i => (b i).tiles) :=
  (u.net.f.restrict u.hole.neg).sum u.ports
theorem Ribbon.rays (u : G.Ribbon b) : G.Enum (fun i => (b i).rays) :=
  (u.net.d.sum (u.ports.sum u.ports)).transfer (fun i => (b i).expand) (fun i => (b i).shrink)
    (fun i => (b i).expand_shrink) (fun i => (b i).shrink_expand)

end Ctx
end Planar.SCPU

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout Cell
variable {I : Type} {G : Ctx I} {b : I → Board}

theorem Ribbon.fan (u : G.Ribbon b) : G.Network (fun i => (b i).fan) := by
  apply Network.form u.hubs u.rays u.tiles
  apply ReadAt.transfer (fun i => (b i).expand) (fun i => (b i).shrink)
    (fun i => (b i).expand_shrink) (fun i => (b i).shrink_expand)
  apply ReadAt.sum
  · intro J H f e h m
    have a := u.pull h
    exact (a.net.vertex m).timesTwo.fields (a.net.rev m).timesTwo
      (a.entry (a.net.rot m)) (a.base m)
  · apply ReadAt.sum
    · intro J H f e h m
      have a := u.pull h
      have v : H.Idx (fun j => (b (f j)).d.key (e j).val) := m
      exact (a.net.vertex v).timesTwo.fields v.timesTwoPlus.timesTwoPlus
        v.timesTwo (a.pre v).timesTwoPlus
    · intro J H f e h m
      have a := u.pull h
      have v : H.Idx (fun j => (b (f j)).d.key (e j).val) := m
      exact (a.net.face v).timesTwoPlus.fields v.timesTwo.timesTwoPlus
        (a.pre v).timesTwoPlus.timesTwoPlus v.timesTwoPlus

end Planar.SCPU.Ctx
