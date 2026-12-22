module
public import Planar.SFiber

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell

noncomputable def Net.sub (b : Net) (s : b.A.Restriction b.face) : Net :=
  let ok := s.valid b.d.index
  let d := b.d.restrict s.keep
  ⟨_,_,_,s.small,s.label,ok,b.v.restrict (b.A.Active s.keep),d,d.image s.label ok.regions.full⟩

noncomputable def Board.sub (b : Board) {P : b.p.region.Tile → Prop}
    (w : b.p.Bonded P) : Board :=
  let t := b.net.sub (b.p.region.side w)
  ⟨b.p.sectionOf w,t.v,t.d,t.f,by
    change b.p.region.stamp.map (fun e d => e d.val) = some t.d.key
    rw [b.stamped];rfl⟩

namespace Ctx
variable {I : Type} {G : Ctx I} {b : I → Net}
   {s : ∀ i, (b i).A.Restriction (b i).face} {p : ∀ i, (b i).D → Prop}

theorem Network.active (a : G.Network b) (t : G.Inspect (fun i => (b i).d) p) :
    G.Inspect (fun i => (b i).v) (fun i => (b i).A.Active (p i)) := by
  intro J H f v h m
  have z := a.d.pull h
  have r := h.comp z.access
  have w := a.pull r
  exact z.search _ ((t r z.idx).and (w.v.eq (w.vertex z.idx) (m.pull z.access)))

theorem Network.turn (a : G.Network b) :
    G.Follow (fun i => (b i).d) (fun i => (b i).A.rot) :=
  fun ⦃_ _ _ _⦄ h m => (a.pull h).rot m

theorem Network.rotation (a : G.Network b)
    (t : G.Inspect (fun i => (b i).d) (fun i => (s i).keep)) :
    G.Follow (fun i => ((b i).sub (s i)).d) (fun i => (s i).small.rot) :=
  a.turn.jump a.d t (fun i => (b i).ok.stars)

theorem Network.reverse (a : G.Network b) (s : ∀ i, (b i).A.Restriction (b i).face) :
    G.Follow (fun i => ((b i).sub (s i)).d) (fun i => (s i).small.rev) :=
  fun ⦃_ _ _ x⦄ h m => (a.pull h).rev (e:=fun j => (x j).val) m

theorem Network.sub (a : G.Network b)
    (t : G.Inspect (fun i => (b i).d) (fun i => (s i).keep)) :
    G.Network (fun i => (b i).sub (s i)) := by
  have rot := a.rotation (s:=s) t
  have rev := a.reverse s
  have n : G.Follow (fun i => ((b i).sub (s i)).d) (fun i => (s i).small.next) :=
    fun ⦃_ _ _ _⦄ h m => rot h (rev h m)
  have d := a.d.restrict t
  let o i := ((b i).sub (s i)).ok.regions
  have eq := n.orbit d (v:=fun i => (s i).label) o
  have g := d.image (g:=fun i => (s i).label) eq (fun i => (o i).full)
  refine ⟨a.v.restrict (a.active t),d,g,?_⟩
  intro J H f x h m
  have q := (d.pull h).project (g:=fun j => (s (f j)).label) (eq.pull h)
    (fun j => (o (f j)).full) m
  exact ⟨(a.pull h).vertex (e:=fun j => (x j).val) m,rev h m,rot h m,q⟩

end Ctx
end Planar.SCPU

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell
variable {I : Type} {G : Ctx I} {b : I → Board} {P : ∀ i, (b i).p.region.Tile → Prop}

theorem Ribbon.fromPort (a : G.Network (fun i => (b i).net))
    (t : G.Inspect (fun i => (b i).d) (fun i => (b i).p.region.port)) : G.Ribbon b := by
  refine ⟨a,?_⟩
  intro J H f v h m
  have z := a.d.pull h
  have r := h.comp z.access
  have w := a.pull r
  let q j e := (b (f j)).p.face e = v j ∧ (b (f j)).p.region.port e
  refine (z.search q ((w.f.eq (w.face z.idx) (m.pull z.access)).and (t r z.idx))).same ?_
  intro i
  constructor
  · rintro ⟨e,p,g⟩
    exact Eq.mp (congrArg (b (f i)).p.region.hole p) g
  · intro yes
    obtain ⟨e,e₁⟩ := (b (f i)).p.G.regions.full (v i)
    exact ⟨e,e₁,Eq.mpr (congrArg (b (f i)).p.region.hole e₁) yes⟩

theorem Ribbon.sub (a : G.Ribbon b) (t : G.Inspect (fun i => (b i).tiles) P)
    (ok : ∀ i, (b i).p.Bonded (P i)) :
    G.Ribbon (fun i => (b i).sub (ok i)) := by
  let s (i : I) : (b i).net.A.Restriction (b i).net.face := (b i).p.region.side (ok i)
  apply Ribbon.fromPort (Network.sub (b:=fun i => (b i).net) (s:=s) a.net (a.keep t))
  intro J H f e h m
  let x (j : J) : (b (f j)).p.D := (e j).val
  have k : H.Idx (fun j => (b (f j)).d.key (x j)) := m
  exact ((a.port h k).or (a.owns t h k).neg).same
    (fun i => ((b (f i)).p.region.child_port (b (f i)).p.G (ok (f i)) (e i)).symm)

theorem Ribbon.child (a : G.Ribbon b) {k : I → Phase}
    {s : ∀ i, (b i).p.Split (k i)} (t : G.Inspect (fun i => (b i).tiles) (fun i => (s i).P))
    (j : Bool) : G.Ribbon (fun i => (b i).sub ((s i).bond j)) := by
  apply a.sub _ (fun i => (s i).bond j)
  cases j
  · exact t
  · exact t.neg

end Planar.SCPU.Ctx
