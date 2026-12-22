module
public import Planar.SChannelRead

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell RExtension

namespace Site
variable (s : Site) (W : Nat)
def dartInfo (e : s.p.D) := pair (nat (s.a.v (s.p.A.vertex e)))
  (pair (nat (s.a.v (s.p.A.End e))) (nat ((s.high W).low e)))
noncomputable def blueprint :=
  pair s.a.info (pair (pair (nat s.pad) (pair (nat s.cap) (nat s.fee)))
    (pair (seq (fun e => nat (s.dart e)) s.list) (sparse s.dart (s.dartInfo W) s.list)))
end Site

/-- A spatial board with an inherited dart naming function and a price code. -/
structure Drawing where
  b : Board
  name : b.p.D → Nat
  same : name = b.d.key
  pad : Nat
  cap : Nat
  code : b.p.A.Code pad cap
  fee : Nat

noncomputable def Drawing.site (s : Drawing) : Site :=
  ⟨s.b.p,s.b.atlas,s.name,by rw [s.same];exact s.b.d.inj,
    s.b.d.xs,s.b.d.perm s.b.p.G.darts,s.pad,s.cap,s.code,s.fee⟩

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {s : I → Drawing} {q : I → Site} {W : Nat}

structure Drawn (G : Ctx I) (s : I → Drawing) : Prop where
  ribbon : G.Ribbon (fun i => (s i).b)
  pad : G.Idx (fun i => (s i).pad)
  cap : G.Idx (fun i => (s i).cap)
  fee : G.Idx (fun i => (s i).fee)
  low : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (s (f j)).b.p.D⦄,
    Access G H f → H.Idx (fun j => (s (f j)).b.d.key (x j)) →
    H.Idx (fun j => (s (f j)).code.low (x j))

theorem Drawn.pull (a : G.Drawn s) (h : Access G H f) : H.Drawn (fun j => s (f j)) :=
  ⟨a.ribbon.pull h,a.pad.pull h,a.cap.pull h,a.fee.pull h,fun ⦃_ _ _ _⦄ z => a.low (h.comp z)⟩

theorem Drawn.high (a : G.Drawn s) (W : Nat) {x : ∀ i, (s i).b.p.D}
    (t : G.Idx (fun i => (s i).b.d.key (x i))) :
    G.Idx (fun i => ((s i).site.high W).low (x i)) :=
  a.ribbon.stack (code:=fun i => (s i).code) a.pad t (a.low (Access.refl _) t) W (W*W)

theorem Drawn.scene (a : G.Drawn s) (k : ∀ i, (s i).b.p.holes ≤ W) :
    G.Scene (fun i => (s i).site) W := by
  refine ⟨a.ribbon.survey,fun i => Nat.le_trans (Nat.le_of_eq (s i).b.atlas.count) (k i),
    a.ribbon.markList.list,?_,a.pad,a.cap,a.fee,?_⟩
  · have v : (fun i => (s i).site.dart) = (fun i => (s i).b.d.key) :=
      funext (fun i => (s i).same)
    rw [v]
    exact a.ribbon.net.d.ro
  · intro J H f e h m
    have r : H.Idx (fun j => (s (f j)).b.d.key (e j)) :=
      m.same (fun j => congrFun (s (f j)).same (e j))
    have z := a.pull h
    exact ⟨z.ribbon.net.vertex r,z.ribbon.net.dest r,z.high W r⟩

theorem Drawn.blueprint (a : G.Drawn s) (k : ∀ i, (s i).b.p.holes ≤ W) :
    G.Fast (fun i => (s i).site.blueprint W) := by
  have z := a.scene k
  have d := z.darts
  have l : G.Small (fun i => (s i).site.list.length) :=
    a.ribbon.few_h.le (fun i => Nat.le_of_eq (s i).site.length)
  refine a.ribbon.info.pair ((a.pad.1.pair (a.cap.1.pair a.fee.1)).pair
    (d.list.pair ((d.tabulate (fun i => (s i).site.dartInfo W) ?_).quick l)))
  obtain ⟨v,e,r⟩ := z.info d.access d.code
  exact v.1.pair (e.1.pair r.1)

structure ScaleAt (G : Ctx I) (q : I → Site) (W : Nat) : Prop where
  style : G.Style (p:=fun i => (q i).p) (fun i => (q i).a)
  dart : G.Codes (A:=fun i => (q i).p.D) (fun i => (q i).dart)
  pad : G.Count (fun i => (q i).pad)
  cap : G.Count (fun i => (q i).cap)
  fee : G.Count (fun i => (q i).fee)
  width : ∀ i, (q i).a.holes.length ≤ W

theorem ScaleAt.pull (a : G.ScaleAt q W) (h : Access G H f) :
    H.ScaleAt (fun j => q (f j)) W :=
  ⟨a.style.pull h,a.dart.pull h,a.pad.pull h,a.cap.pull h,a.fee.pull h,fun _ => a.width _⟩

theorem ScaleAt.scene (a : G.ScaleAt q W) (h : G.Fast (fun i => (q i).blueprint W)) :
    G.Scene q W := by
  have g := h.right.left
  refine ⟨a.style.survey h.left,a.width,h.left.right.right.left,⟨a.dart,h.right.right.left⟩,
    ⟨g.left,a.pad⟩,⟨g.right.left,a.cap⟩,⟨g.right.right,a.fee⟩,?_⟩
  intro J H f x t k
  have y := Fast.entry (A:=fun j => (q (f j)).p.D) (e:=fun j => (q (f j)).dart)
    (L:=fun j => (q (f j)).list) (f:=fun j => (q (f j)).dartInfo W)
    (x:=x) (h.right.right.right.pull t) (fun j => (q (f j)).one)
    (fun j => (q (f j)).mem _) k
  have z := a.style.name.pull t
  refine ⟨⟨y.left,z.count _⟩,⟨y.right.left,z.count _⟩,y.right.right,?_⟩
  have u := (a.pad.enlarge a.style.h (W*W)).pull t
  exact ((Count.const H 2).mul u).mono
    (fun j => Nat.le_of_lt (((q (f j)).high W).low_range (x j)).2)

end Ctx
end Planar.SCPU
