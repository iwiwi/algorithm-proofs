module
public import Planar.STurns

@[expose] public section

namespace Planar.SCPU
open Target QAugment QCircuit QCircuit.Layout QSplit QCap QArtificial Cell
variable {D E : Nat}

theorem Board.cap_image (p : QPiece.Piece) (d : Dict p.D)
    (k : p.region.stamp = some d.key) (M) (t : ∀ x, d.key x ≤ M) :
    (Board.mk p (d.image p.A.vertex p.G.stars.full) d (d.image p.face p.G.regions.full) k).Cap p.h M :=
  ⟨Nat.le_refl _,fun x => t (d.rep p.A.vertex p.G.stars.full x),t,
   fun x => t (d.rep p.face p.G.regions.full x)⟩

namespace Problem
variable (a : Problem D E)

noncomputable def piece : QPiece.Piece :=
  let p := QRoot.root a.g a.ok
  {p with region := {p.region with stamp := some (aug a.r).key}}

noncomputable def board : Board :=
  ⟨a.piece,(aug a.r).image _ a.piece.G.stars.full,aug a.r,
    (aug a.r).image _ a.piece.G.regions.full,rfl⟩

theorem holes : a.board.p.holes = 0 := QRoot.holes a.g a.ok
theorem corners : a.board.p.marks = 0 := QRoot.corners a.g a.ok
theorem cap : a.board.Cap (QRoot.H a.m a.k) (4*(4*(4*(2*a.r+1)))) :=
  Board.cap_image a.piece (aug a.r) rfl _ (fun x => Nat.le_of_lt (aug_limit (r:=a.r) x))

noncomputable def old (x : Fin a.n) : a.board.p.V := oldNode a.g x
noncomputable def wire (e : Fin a.m) : a.board.p.D := QRoot.wire a.k e
noncomputable def prices (w : Weights a.m) : a.board.p.D → Nat := amount a.k a.fee w

noncomputable def pin (x : Fin a.n) : Dart a.r :=
  (Dict.port a.r).rep a.g.atV a.ok.2.2.1 x

theorem pinpoint (x : Fin a.n) :
    a.board.p.A.vertex (Ray.edge (.start (a.pin x))) = a.old x :=
  congrArg (oldNode a.g) ((Dict.port a.r).rep_ok a.g.atV a.ok.2.2.1 x)

noncomputable def lookup :=
  pair ((Dict.fin a.n).record (fun x => nat (a.board.v.key (a.old x))))
    ((Dict.fin a.m).record (fun e => nat (a.board.d.key (a.wire e))))

end Problem

namespace Ctx
variable {I : Type} {G : Ctx I} {a : I → Problem D E} {w : ∀ i, Weights (a i).m}

theorem Given.ribbon (g : G.Given a w) : G.Ribbon (fun i => (a i).board) := by
  have d := g.aug
  have h : G.Follow (fun i => SCPU.aug (a i).r) (fun i => (a i).piece.A.next) :=
    fun ⦃_ _ _ _⦄ t m => g.turn t (g.reverse t m)
  have v := g.turn.orbit d (v:=fun i => (a i).piece.A.vertex) (fun i => (a i).piece.G.stars)
  have r := h.orbit d (v:=fun i => (a i).piece.face) (fun i => (a i).piece.G.regions)
  refine ⟨⟨d.image v (fun i => (a i).piece.G.stars.full),d,
    d.image r (fun i => (a i).piece.G.regions.full),?_⟩,fun ⦃_ H _ _⦄ _ _ => Check.const H False⟩
  intro J H f x t m
  have z := d.pull t
  exact ⟨z.project (g:=fun j => (a (f j)).piece.A.vertex) (v.pull t)
      (fun j => (a (f j)).piece.G.stars.full) m,
    g.reverse t m,g.turn t m,
    z.project (g:=fun j => (a (f j)).piece.face) (r.pull t)
      (fun j => (a (f j)).piece.G.regions.full) m⟩

theorem Given.pin (g : G.Given a w) {x : ∀ i, Fin (a i).n} (m : G.Idx (fun i => (x i).val)) :
    G.Idx (fun i => (Dict.port (a i).r).key ((a i).pin (x i))) := by
  have v := g.edges.port
  have h := v.access
  have r := g.atV h v.idx
  have z : (G.each (fun i => Dict.port (a i).r)).Idx (fun j => ((a j.i).g.atV j.x).val) :=
    ⟨r,(g.n.2.pull h).mono (fun _ => Nat.le_of_lt (Fin.isLt _))⟩
  exact v.find (fun i e => (a i).g.atV e = x i) (fun i => (a i).ok.2.2.1 (x i))
    ((Check.eq z (m.pull h)).same (fun _ => Fin.ext_iff.symm))

theorem Given.old (g : G.Given a w) {x : ∀ i, Fin (a i).n} (m : G.Idx (fun i => (x i).val)) :
    G.Idx (fun i => (a i).board.v.key ((a i).old (x i))) := by
  have h := (g.pin (x:=x) m).timesTwo.timesTwo.timesTwo
  let e (i : I) : (a i).board.net.D := Ray.edge (Part.start ((a i).pin (x i)))
  exact (g.ribbon.net.vertex (e:=e) h).same
    (fun i => congrArg (a i).board.v.key ((a i).pinpoint (x i)))

theorem Given.wire (_ : G.Given a w) {e : ∀ i, Fin (a i).m} (m : G.Idx (fun i => (e i).val)) :
    G.Idx (fun i => (a i).board.d.key ((a i).wire (e i))) :=
  m.timesTwo.timesTwo.timesTwoPlus.timesTwo.timesTwo

theorem Given.lookup (g : G.Given a w) : G.Fast (fun i => (a i).lookup) :=
  (g.vertices.tab (fun i x => nat ((a i).board.v.key ((a i).old x))) (((g.pull g.vertices.access).old (x:=Item.x) g.vertices.idx).1)).pair
    (g.actual.tab (fun i x => nat ((a i).board.d.key ((a i).wire x))) (((g.pull g.actual.access).wire (e:=Item.x) g.actual.idx).1))

end Ctx
end Planar.SCPU
