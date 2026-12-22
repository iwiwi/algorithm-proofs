module
public import Planar.SMark

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece QFace Cell
open scoped Classical
variable {I : Type} {G : Ctx I} {b : I → Board}
   {x : ∀ i, (b i).p.V} {e : ∀ i, (b i).p.D}
   {j : ∀ i, (b i).p.F} {n : I → Nat}
   {A : I → Type} {d : ∀ i, Dict (A i)} {g : ∀ i, A i → A i} {y : ∀ i, A i}

theorem Follow.visit (v : G.Follow d g) (u : G.Enum d)
    (m : G.Idx (fun i => (d i).key (y i))) (p : G.Idx n) (h : G.Small n) :
    G.Idx (fun i => (d i).key (QFace.visit (g i) (y i) (n i))) := by
  let a i k := nat ((d i).key (QFace.visit (g i) (y i) k))
  refine ⟨(linear p a m.1 ?_).quick h,u.codes.count _⟩
  let z := withPrev_access G n a
  let r (j : Place n) := QFace.visit (g j.i) (y j.i) j.j
  exact (v (x:=r) z ⟨withPrev_cell G n a,(u.codes.pull z).count r⟩).1

theorem Ribbon.active (a : G.Ribbon b) :
    G.Inspect (fun i => (b i).v) (fun i => (b i).p.active) := by
  intro J H f v h m
  have z := a.net.d.pull h
  have r := h.comp z.access
  have w := a.net.pull r
  exact z.search _ ((w.v.eq (w.vertex z.idx) (m.pull z.access)).and (a.port r z.idx))

theorem Ribbon.corner (a : G.Ribbon b) (m : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (b i).d.key ((b i).corner (x i))) := by
  have y := a.net.d
  have r := a.net.pull y.access
  exact y.find (fun i => (b i).allowed (x i)) (fun i => (b i).port_exists _)
    ((r.v.eq (r.vertex y.idx) (m.pull y.access)).and
      (((a.active.run m).pull y.access).imp (a.port.each y)))

theorem Ribbon.rim (a : G.Ribbon b) (m : G.Idx (fun i => (b i).f.key (j i))) :
    G.Idx (fun i => (b i).p.rim (j i)) := by
  have y := a.net.d
  have r := a.net.pull y.access
  exact y.count (fun i => (b i).p.G.darts) (fun i d => (b i).p.face d = j i)
    (r.f.eq (r.face y.idx) (m.pull y.access))

theorem Ribbon.few_rim (a : G.Ribbon b) (j : ∀ i, (b i).p.F) :
    G.Small (fun i => (b i).p.rim (j i)) := a.few_h.le (fun _ => Board.rim_le ..)

theorem Ribbon.atD (a : G.Ribbon b) (m : G.Idx (fun i => (b i).f.key (j i)))
    (k : G.Idx n) (v : ∀ i, n i < (b i).p.rim (j i)) :
    G.Idx (fun i => (b i).d.key (((b i).line (j i)).atD (n i))) := by
  have y : G.Follow (fun i => (b i).d) (fun i => (b i).p.A.next) :=
    fun ⦃_ _ _ _⦄ h l => (a.net.pull h).next l
  exact y.visit a.net.d (a.delegate m) k ((a.few_rim j).le (fun i => Nat.le_of_lt (v i)))

theorem Ribbon.point (a : G.Ribbon b) (m : G.Idx (fun i => (b i).f.key (j i)))
    (k : G.Idx n) (v : ∀ i, n i < (b i).p.rim (j i)) :
    G.Idx (fun i => (b i).v.key (((b i).line (j i)).point (n i))) :=
  a.net.vertex (a.atD m k v)

theorem Ribbon.number (a : G.Ribbon b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => offset (b i).p.A.next ((b i).start ((b i).p.face (e i))) (e i)) := by
  let j i := (b i).p.face (e i)
  have l := a.net.face m
  have y := Enum.fin (a.rim l) (a.few_rim j)
  let t i : Fin ((b i).p.rim (j i)) := ⟨_,(b i).bounded (j i) (d:=e i) rfl⟩
  let p i (k : Fin ((b i).p.rim (j i))) := ((b i).line (j i)).atD k.val = e i
  apply y.one p t
  · intro i
    exact (offset_ok (((b i).p.G.regions.iff _ _).mp ((b i).start_face (j i)))).1
  · intro i x q
    apply Fin.ext
    change QFace.visit (b i).p.A.next ((b i).start (j i)) x.val = e i at q
    exact ((b i).numbered (j i) x.isLt).symm.trans (congrArg
      (offset (b i).p.A.next ((b i).start (j i))) q)
  · have g := a.pull y.access
    let r (v : Item (fun i => (Dict.fin ((b i).p.rim (j i))).xs)) := v.x.val
    have q := g.atD (l.pull y.access) (n:=r) y.idx (fun v => v.x.isLt)
    exact g.net.d.eq q (m.pull y.access)

theorem Ribbon.locate (a : G.Ribbon b) (m : G.Idx (fun i => (b i).v.key (x i))) :
    G.Idx (fun i => (b i).f.key ((b i).atFace (x i))) ∧
    G.Idx (fun i => (b i).pos (x i)) :=
  ⟨a.net.face (a.corner m),a.number (a.corner m)⟩

theorem Ribbon.markList (a : G.Ribbon b) :
    G.Roster (fun i => (b i).v.key) (fun i => (b i).atlas.marks) :=
  ⟨a.net.v.codes,a.net.v.menu.keep _ (a.active.each a.net.v)⟩

theorem Ribbon.holeList (a : G.Ribbon b) :
    G.Roster (fun i => (b i).f.key) (fun i => (b i).atlas.holes) :=
  ⟨a.net.f.codes,a.net.f.menu.keep _ (a.hole.each a.net.f)⟩

end Planar.SCPU.Ctx
