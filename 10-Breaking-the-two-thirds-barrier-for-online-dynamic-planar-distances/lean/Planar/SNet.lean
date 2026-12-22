module
public import Planar.SWave

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout Cell
open scoped Classical

noncomputable def Dict.index {A : Type} (d : Dict A) : Index A d.size :=
  let u (x : A) := List.mem_iff_get.mp (d.full x)
  ⟨fun x => (u x).choose,d.xs.get,fun x => (u x).choose_spec,fun i =>
    get_inj d.uniq (u (d.xs.get i)).choose_spec⟩

structure Net where
  V : Type
  D : Type
  F : Type
  A : Layout V D
  face : D → F
  ok : A.Valid face
  v : Dict V
  d : Dict D
  f : Dict F

namespace Net

def dual (b : Net) : Net :=
  ⟨b.F,b.D,b.V,b.A.mirror b.face,b.A.vertex,b.ok.mirror,b.f,b.d,b.v⟩

def edge (b : Net) (S : b.D → Prop) (x y : b.V) :=
  ∃ d, b.A.vertex d = x ∧ b.A.End d = y ∧ S d

def induced (b : Net) (p : b.V → Prop) (d : b.D) := p (b.A.vertex d) ∧ p (b.A.End d)

theorem component (b : Net) (p : b.V → Prop) (x y : b.V) :
    b.A.Component p x y ↔ p x ∧ Reach (b.edge (b.induced p)) x y := by
  refine ⟨fun h => ⟨h.1,?_⟩,?_⟩
  · have eq := h.2.2 (Reach (b.edge (b.induced p)) x) (by
      intro d a z
      apply propext
      refine ⟨fun m => m.more ⟨d,rfl,rfl,a,z⟩,fun m => m.more ⟨b.A.rev d,rfl,?_,z,?_⟩⟩
      · rw [End,b.ok.dual]
      · rwa [End,b.ok.dual])
    exact Eq.mp eq Reach.start
  · rintro ⟨a,k⟩
    refine k _ ?_ (Component.self b.A a)
    rintro u v m ⟨d,rfl,rfl,_,q⟩
    exact Component.next m q

theorem connected (b : Net) (p : b.V → Prop) :
    b.A.Connected p ↔ ∀ x y, p x → p y → b.A.Component p x y :=
  ⟨fun h x y u v => ⟨u,v,fun q k => h q k x y u v⟩,fun h q t x y u v => (h x y u v).2.2 q t⟩

end Net
namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Net}
    {A : I → Type} {d : ∀ i, Dict (A i)} {p : ∀ i, A i → Prop} {a : ∀ i, A i}
    {e : ∀ i, (b i).D} {P : ∀ i, (b i).V → Prop} {S : ∀ i, (b i).D → Prop}
    {x y : ∀ i, (b i).V}

def Inspect (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) (p : ∀ i, A i → Prop) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, A (f j)⦄,
    Access G H f → H.Idx (fun j => (d (f j)).key (x j)) → H.Check (fun j => p (f j) (x j))

theorem Inspect.pull (u : G.Inspect d p) (h : Access G H f) :
    H.Inspect (A:=fun j => A (f j)) (fun j => d (f j)) (fun j => p (f j)) :=
  fun ⦃_ _ _ _⦄ k => u (h.comp k)

theorem Inspect.run (u : G.Inspect d p) (q : G.Idx (fun i => (d i).key (a i))) :
    G.Check (fun i => p i (a i)) := u (Access.refl _) q

theorem Inspect.neg (u : G.Inspect d p) : G.Inspect d (fun i => Neg (p i)) :=
  fun ⦃_ _ _ _⦄ h k => (u h k).neg

theorem Inspect.top (G : Ctx I) (d : ∀ i, Dict (A i)) : G.Inspect d (fun _ _ => True) :=
  fun ⦃_ _ _ _⦄ _ _ => Check.const _ _

theorem Inspect.each (u : G.Inspect d p) (t : G.Enum d) :
    (G.each d).Check (fun j => p j.i j.x) := u t.access t.idx

theorem Inspect.count {n : I → Nat} (u : G.Inspect d p) (t : G.Enum d)
    (w : ∀ i, Index (A i) (n i)) : G.Idx (fun i => (w i).count (p i)) :=
  t.count w p (u.each t)

structure Network (G : Ctx I) (b : I → Net) : Prop where
  v : G.Enum (fun i => (b i).v)
  d : G.Enum (fun i => (b i).d)
  f : G.Enum (fun i => (b i).f)
  get : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃e : ∀ j, (b (f j)).D⦄, Access G H f →
    H.Idx (fun j => (b (f j)).d.key (e j)) →
    H.Idx (fun j => (b (f j)).v.key ((b (f j)).A.vertex (e j))) ∧
    H.Idx (fun j => (b (f j)).d.key ((b (f j)).A.rev (e j))) ∧
    H.Idx (fun j => (b (f j)).d.key ((b (f j)).A.rot (e j))) ∧
    H.Idx (fun j => (b (f j)).f.key ((b (f j)).face (e j)))

theorem Network.pull (w : G.Network b) (h : Access G H f) : H.Network (fun j => b (f j)) :=
  ⟨w.v.pull h,w.d.pull h,w.f.pull h,fun ⦃_ _ _ _⦄ k => w.get (h.comp k)⟩

theorem Network.vertex (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).v.key ((b i).A.vertex (e i))) := (w.get (Access.refl _) m).1
theorem Network.rev (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).d.key ((b i).A.rev (e i))) := (w.get (Access.refl _) m).2.1
theorem Network.rot (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).d.key ((b i).A.rot (e i))) := (w.get (Access.refl _) m).2.2.1
theorem Network.face (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).f.key ((b i).face (e i))) := (w.get (Access.refl _) m).2.2.2
theorem Network.dest (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).v.key ((b i).A.End (e i))) := w.vertex (w.rev m)
theorem Network.next (w : G.Network b) (m : G.Idx (fun i => (b i).d.key (e i))) :
    G.Idx (fun i => (b i).d.key ((b i).A.next (e i))) := w.rot (w.rev m)

theorem Network.dual (w : G.Network b) : G.Network (fun i => (b i).dual) := by
  refine ⟨w.f,w.d,w.v,?_⟩
  intro J H f e h m
  have z := w.pull h
  exact ⟨z.face m,z.rev m,z.next m,z.vertex m⟩

theorem Network.edge (w : G.Network b) (t : G.Inspect (fun i => (b i).d) S) :
    G.Adj (fun i => (b i).v) (fun i => (b i).edge (S i)) := by
  intro J H f x y h m n
  have u := w.d.pull h
  apply u.search
  have a := h.comp u.access
  have z := w.pull a
  exact (z.v.eq (z.vertex u.idx) (m.pull u.access)).and
    ((z.v.eq (z.dest u.idx) (n.pull u.access)).and (t a u.idx))

theorem Network.component (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P)
    (m : G.Idx (fun i => (b i).v.key (x i))) (n : G.Idx (fun i => (b i).v.key (y i))) :
    G.Check (fun i => (b i).A.Component (P i) (x i) (y i)) := by
  have r : G.Inspect (fun i => (b i).d) (fun i => (b i).induced (P i)) :=
    fun ⦃_ _ _ _⦄ h l => (t h ((w.pull h).vertex l)).and (t h ((w.pull h).dest l))
  exact ((t.run m).and ((w.edge r).reach w.v m n)).same (fun i => ((b i).component ..).symm)

theorem Network.part (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P)
    (m : G.Idx (fun i => (b i).v.key (x i))) :
    G.Inspect (fun i => (b i).v) (fun i => (b i).A.Component (P i) (x i)) :=
  fun ⦃_ _ _ _⦄ h l => (w.pull h).component (t.pull h) (m.pull h) l

theorem Network.fill (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P)
    (m : G.Idx (fun i => (b i).v.key (x i))) (n : G.Idx (fun i => (b i).v.key (y i))) :
    G.Inspect (fun i => (b i).v) (fun i => (b i).A.fill (P i) (x i) (y i)) :=
  (w.part (w.part t m).neg n).neg

end Ctx
end Planar.SCPU

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout Cell
variable {I : Type} {G : Ctx I} {b : I → Net}
    {P : ∀ i, (b i).V → Prop} {Q : ∀ i, (b i).F → Prop}

theorem Network.connected (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P) :
    G.Check (fun i => (b i).A.Connected (P i)) := by
  apply Check.same (p:=fun i => ∀ x y, P i x → P i y → (b i).A.Component (P i) x y)
    _ (fun i => ((b i).connected _).symm)
  apply w.v.all
  have a := w.v.pull w.v.access
  apply a.all
  have h := w.v.access.comp a.access
  have x := w.v.idx.pull a.access
  exact (t h x).imp ((t h a.idx).imp ((w.pull h).component (t.pull h) x a.idx))

theorem Network.cut (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).A.Cut (P i)) :=
  fun ⦃_ _ _ _⦄ h m => (t h ((w.pull h).vertex m)).ne (t h ((w.pull h).dest m))

theorem Network.cross (w : G.Network b) (t : G.Inspect (fun i => (b i).f) Q) :
    G.Inspect (fun i => (b i).d) (fun i => (b i).A.Cross (b i).face (Q i)) :=
  w.dual.cut t

theorem Network.bond (w : G.Network b) (t : G.Inspect (fun i => (b i).v) P) :
    G.Check (fun i => (b i).A.Bond (P i)) :=
  ((w.connected t).and ((w.connected t.neg).and
    (w.d.search _ ((w.cut t).each w.d)))).same
    (fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.yes,h.no,h.hit⟩⟩)

end Planar.SCPU.Ctx
