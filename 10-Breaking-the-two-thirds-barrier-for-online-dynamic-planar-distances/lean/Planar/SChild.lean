module
public import Planar.SBlueprint

@[expose] public section

namespace Planar.SCPU
open QCircuit QPiece Cell RExtension

namespace Drawing
variable (s : Drawing) (w : Batch s.b) (W : Nat)

noncomputable def branch : Branch s.site where
  C := w.C
  a i := (w.atLeaf i).atlas
  names := w.sameV
  darts i := (w.atLeaf i).d.xs
  order i := (w.atLeaf i).d.perm (w.C.child i).G.darts
  tag := w.ids.key
  inj := w.ids.inj
  children := w.ids.xs
  perm := w.ids.perm w.C.idx
  loc x := w.C.host (s.b.corner x)
  hit x := by
    let e := s.b.corner x
    exact ⟨(w.C.child (w.C.host e)).A.vertex (w.C.localDart e),
      ((w.C.atChild (w.C.host e)).vertex (w.C.localDart e)).trans
        ((congrArg s.b.p.A.vertex (w.C.place e)).trans (s.b.corner_ok x).1)⟩

noncomputable def sub (i : w.C.I) : Drawing where
  b := w.atLeaf i
  name e := s.name ((w.C.atChild i).d e)
  same := by funext e;rw [s.same];exact (w.sameD i e).symm
  pad := enlarge s.pad s.b.p.h (W*W)
  cap := s.cap
  code := (w.C.atChild i).code (s.site.high W)
  fee := s.fee

theorem child (i : w.C.I) : (s.sub w W i).site = (s.branch w).sub W i := rfl

noncomputable def navigation :=
  pair w.ids.names (pair (nat w.C.dimension)
    (pair (s.b.d.record (fun e => nat (w.who e)))
      (s.b.v.record (fun x => nat (w.who (s.b.corner x))))))

end Drawing
namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {s : I → Drawing}
    {W : Nat} {w : ∀ i, Batch (s i).b} {x : ∀ i, (w i).C.I}
    {h m : I → Nat}

theorem Drawn.child (u : G.Drawn s) (W : Nat) (a : G.Collected (b:=fun i => (s i).b) w)
    (j : G.Idx (fun i => (w i).ids.key (x i))) :
    G.Drawn (fun i => (s i).sub (w i) W (x i)) := by
  refine ⟨a.child u.ribbon j,u.pad.enlarge u.ribbon.h (W*W),u.cap,u.fee,?_⟩
  intro J H f e t k
  let y i := ((w (f i)).C.atChild (x (f i))).d (e i)
  have l : H.Idx (fun i => (s (f i)).b.d.key (y i)) :=
    k.same (fun i => (w (f i)).sameD _ _)
  exact (u.pull t).high W l

structure Capacities (G : Ctx I) (s : I → Drawing) : Prop where
  keys : ∃ m, G.Count m ∧ ∀ i, (s i).b.Cap (s i).b.p.h (m i)
  h : G.Count (fun i => (s i).b.p.h)
  pad : G.Count (fun i => (s i).pad)
  cap : G.Count (fun i => (s i).cap)
  fee : G.Count (fun i => (s i).fee)

theorem Capacities.pull (u : G.Capacities s) (t : Access G H f) :
    H.Capacities (fun j => s (f j)) := by
  obtain ⟨m,c,a⟩ := u.keys
  exact ⟨⟨_,c.pull t,fun _ => a _⟩,u.h.pull t,u.pad.pull t,u.cap.pull t,u.fee.pull t⟩

theorem Capacities.child (u : G.Capacities s) (w : ∀ i, Batch (s i).b) (W : Nat)
    (x : ∀ i, (w i).C.I) : G.Capacities (fun i => (s i).sub (w i) W (x i)) := by
  obtain ⟨m,c,z⟩ := u.keys
  have a (i) := (w i).cap (x i) (z i)
  refine ⟨⟨_,c,fun i => ⟨Nat.le_refl _,(a i).v,(a i).d,(a i).f⟩⟩,
    u.h.mono (fun i => (a i).vol),u.pad.enlarge u.h (W*W),u.cap,u.fee⟩

theorem Capacities.scale (u : G.Capacities s) (k : ∀ i, (s i).b.p.holes ≤ W) :
    G.ScaleAt (fun i => (s i).site) W := by
  obtain ⟨m,c,z⟩ := u.keys
  have r (i) : (s i).site.a.holes.length ≤ W := Nat.le_trans (Nat.le_of_eq (s i).b.atlas.count) (k i)
  refine ⟨⟨⟨_,c,fun i => (z i).v⟩,⟨_,c,fun i => (z i).f⟩,u.h,
    (Small.const _ W).le r⟩,⟨_,c,?_⟩,u.pad,u.cap,u.fee,r⟩
  intro i x
  exact Nat.le_trans (Nat.le_of_eq (congrFun (s i).same x)) ((z i).d _)

end Ctx
end Planar.SCPU
