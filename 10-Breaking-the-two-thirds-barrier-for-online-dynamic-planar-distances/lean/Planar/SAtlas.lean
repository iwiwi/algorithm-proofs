module
public import Planar.SCompass
public import Planar.QRimRows

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout QBox QFast Credit RExtension
open scoped Classical

structure Atlas (p : Piece) where
  v : p.V → Nat
  f : p.F → Nat
  inj : ∀ x y, v x = v y → x = y
  face : ∀ x y, f x = f y → x = y
  marks : List p.V
  unique : marks.Nodup
  active : ∀ x, x ∈ marks ↔ p.active x
  holes : List p.F
  distinct : holes.Nodup
  mem : ∀ j, j ∈ holes ↔ p.region.hole j
  line : ∀ j, p.A.Listing p.face (p.rim j)
  head : ∀ j, p.face (line j).first = j
  atFace : p.V → p.F
  pos : p.V → Nat
  place : ∀ x, p.active x → atFace x ∈ holes ∧ pos x < p.rim (atFace x) ∧
    (line (atFace x)).point (pos x) = x
  path : ∀ j k, Compass p.G (p.face (line j).first) (p.face (line k).first)

namespace Atlas
variable {p : Piece} (a : Atlas p) (L : List p.V) (j k : p.F)

def on (j : p.F) (x : p.V) := decide (a.f (a.atFace x) = a.f j)
def part (j : p.F) := L.filter (a.on j)
def offsets (j : p.F) := (a.part L j).map a.pos

theorem count : a.holes.length = p.holes :=
  (p.G.faces.count_list a.distinct a.mem).symm

theorem marked (h : j ∈ a.holes) {i} (u : i < p.rim j) :
    p.active ((a.line j).point i) := by
  refine ⟨(a.line j).atD i,rfl,?_⟩
  change p.region.hole _
  rw [←(a.line j).same _ u,a.head];exact (a.mem j).mp h

theorem part_iff (x : p.V) : x ∈ a.part L j ↔ x ∈ L ∧ a.atFace x = j := by
  simp [part,on]
  exact fun _ => ⟨a.face _ _,fun h => congrArg _ h⟩

theorem short : (a.offsets L j).length ≤ L.length := by
  rw [offsets,List.length_map];exact List.length_filter_le _ _

variable {L}
theorem valid (h : ∀ x ∈ L, p.active x) : inside (a.offsets L j) (p.rim j) := by
  intro i u
  obtain ⟨x,z,rfl⟩ := List.mem_map.mp u
  obtain ⟨b,rfl⟩ := (a.part_iff L j x).mp z
  exact (a.place x (h x b)).2.1

theorem selected (h : ∀ x ∈ L, p.active x) (x : p.V) :
    points (a.line j).point (a.offsets L j) x ↔ x ∈ a.part L j := by
  constructor
  · rintro ⟨i,z,rfl⟩
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp z
    obtain ⟨b,rfl⟩ := (a.part_iff L j x).mp t
    rwa [(a.place x (h x b)).2.2]
  · intro u
    obtain ⟨b,rfl⟩ := (a.part_iff L j x).mp u
    exact ⟨_,List.mem_map.mpr ⟨_,u,rfl⟩,(a.place x (h x b)).2.2⟩

theorem disjoint (z : j ≠ k) : p.face (a.line j).first ≠ p.face (a.line k).first := by
  rwa [a.head,a.head]

end Atlas

structure Pane where
  p : Piece
  a : Atlas p
  pad : Nat
  cap : Nat
  c : p.A.Code pad cap
  w : p.D → Nat

namespace Pane
variable (b : Pane) (L : List b.p.V) (j k : b.p.F)
noncomputable def cost := (snap b.c b.w).dist
noncomputable def model := (snap b.c b.w).model
noncomputable def raised (j k : b.p.F) :=
  (snap (p:=b.p) (grow b.c b.p.h (b.a.path j k).toSign) b.w).dist
noncomputable def levels (j k : b.p.F) :=
  (b.a.path j k).band b.model (b.a.line j) (b.a.line k)
noncomputable def peak (j k : b.p.F) (i l : Nat) :=
  (b.a.path j k).angle b.model (b.a.line j) (b.a.line k) i l

theorem read (i l : Nat) :
    RExtension.wind b.pad b.p.h
      (b.cost ((b.a.line j).point i) ((b.a.line k).point l))
      (b.raised j k ((b.a.line j).point i) ((b.a.line k).point l))
      ((b.a.path j k).turn (b.a.line j) i) ((b.a.path j k).turn (b.a.line k) l) =
      b.peak j k i l :=
  (b.a.path j k).read _ _ b.c b.w b.model rfl (b.p.correct _ ) _ _

noncomputable def diagonal (j : b.p.F) :=
  Rect.carve () (b.a.line j).point (b.a.line j).point
    (QBox.halves (depth (b.p.rim j)) (b.a.offsets L j))

noncomputable def annular (j k : b.p.F) :=
  Rect.carve () (b.a.line j).point (b.a.line k).point
    (QBox.rectangles (b.levels j k) (depth (b.p.rim k)) (b.a.offsets L j) (b.a.offsets L k))

noncomputable def cross (j k : b.p.F) :=
  if b.a.f j = b.a.f k then b.diagonal L j else b.annular L j k

noncomputable def along (j : b.p.F) := b.a.holes.flatMap (b.cross L j)
noncomputable def tiling := b.a.holes.flatMap (b.along L)

variable {L}
theorem data (h : ∀ x ∈ L, b.p.active x) (n : j ≠ k) :
    Data (b.levels j k) (b.a.offsets L j) (b.a.offsets L k) :=
  (b.a.path j k).good b.model _ _ (b.a.disjoint j k n) (b.a.valid j h) (b.a.valid k h)

theorem pair_ok (h : ∀ x ∈ L, b.p.active x) :
    Rect.Tiling (fun _ => b.cost) (b.cross L j k)
      (fun _ x y => x ∈ b.a.part L j ∧ y ∈ b.a.part L k) := by
  unfold cross;split
  · rename_i n
    have := b.a.face j k n
    subst k
    have z := (diagonal_cover b.model (b.a.line j) (b.a.valid j h)).1
    apply (Rect.carved (d:=fun _ => b.cost) z (monge b.model z)).change
    intro t x y; simp [b.a.selected j h]
  · rename_i n
    have z := (b.data j k h (fun e => n (congrArg _ e))).cover (b.a.valid k h).block
    apply (Rect.carved (d:=fun _ => b.cost) z (monge b.model z)).change
    intro t x y; simp [b.a.selected j h,b.a.selected k h]

theorem tiled (h : ∀ x ∈ L, b.p.active x) :
    Rect.Tiling (fun _ => b.cost) (b.tiling L) (fun _ x y => x ∈ L ∧ y ∈ L) := by
  apply (Rect.Tiling.join (L:=b.a.holes) (fun j _ => Rect.Tiling.join (L:=b.a.holes)
    (fun k _ => b.pair_ok j k h))).change
  intro _ x y
  simp only [Atlas.part_iff]
  constructor
  · rintro ⟨_,_,_,_,⟨u,_⟩,v,_⟩;exact ⟨u,v⟩
  · rintro ⟨u,v⟩
    exact ⟨_,(b.a.place _ (h _ u)).1,_,(b.a.place _ (h _ v)).1,⟨u,rfl⟩,v,rfl⟩

end Pane
end Planar.SCPU
