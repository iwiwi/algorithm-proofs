module

public import Diameter.Rotation.QBallot

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! A binary split contains the actual rotation systems and includes
    all retained darts in the child embedding. Ownership of an original
    price will be unique even when the geometric edge is shared. -/
namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout

structure Piece where
  V : Type
  D : Type
  F : Type
  A : Layout V D
  face : D → F
  region : A.Region face
  n : Nat
  h : Nat
  f : Nat
  G : A.Sphere face n h f

namespace Piece

variable (p : Piece)

noncomputable def marks := p.G.darts.count p.region.port
noncomputable def holes := p.G.faces.count p.region.hole
def active := p.region.mark
noncomputable def load := p.region.tally p.G

theorem mark_bound : p.marks ≤ p.h := p.G.darts.bound _

theorem visible : p.G.vertices.count p.active ≤ p.marks := by
  let xs := p.G.darts.select p.region.port
  have hit : ∀ v, p.active v → v ∈ xs.map p.A.vertex := by
    rintro x ⟨d,h,t⟩
    exact List.mem_map.mpr ⟨_,(p.G.darts.mem _ _).mpr t,h⟩
  have z := p.G.vertices.cover hit
  rw [List.length_map,p.G.darts.len] at z
  exact z

theorem vertices : p.n ≤ p.h := by
  have cover : ∀ v, True → v ∈ p.G.darts.list.map p.A.vertex := by
    intro v _
    obtain ⟨d,rfl⟩ := p.G.stars.full v
    exact List.mem_map.mpr ⟨_,p.G.darts.all _,rfl⟩
  have bound := p.G.vertices.cover (P:=fun _ => True) cover
  rwa [p.G.vertices.everything,List.length_map,p.G.darts.length] at bound

theorem faces : p.f ≤ p.h := by
  have cover : ∀ v, True → v ∈ p.G.darts.list.map p.face := by
    intro v _
    obtain ⟨d,rfl⟩ := p.G.regions.full v
    exact List.mem_map.mpr ⟨_,p.G.darts.all _,rfl⟩
  have bound := p.G.faces.cover (P:=fun _ => True) cover
  rwa [p.G.faces.everything,List.length_map,p.G.darts.length] at bound

def Bonded (P : p.region.Tile → Prop) := (p.region.fan.mirror p.region.tile).Bond P

noncomputable def sectionOf {P : p.region.Tile → Prop} (w : p.Bonded P) : Piece :=
  let s := p.region.side w
  ⟨s.Vertex,s.Dart,s.Face,s.small,s.label,p.region.child p.G w,_,_,_,s.subSphere p.G⟩

noncomputable def jump (p : Piece) := Region.sepCost p.h

structure Split (p : Piece) (k : Phase) where
  P : p.region.Tile → Prop
  cert : p.Bonded P
  cost : p.region.boundary p.G P ≤ p.jump
  left : 12*p.region.share p.G P k ≤ 11*p.load k + 12
  right : 12*p.region.share p.G (Neg P) k ≤ 11*p.load k + 12

theorem can_split (k : Phase) (large : 12 ≤ p.h) : Nonempty (p.Split k) := by
  obtain ⟨P,w,limit,l,r⟩ := p.region.ballot_split p.G large k
  exact ⟨⟨P,w,limit,l,r⟩⟩

noncomputable def split (k : Phase) (large : 12 ≤ p.h) : p.Split k :=
  Classical.choice (p.can_split k large)

variable {p : Piece} {k : Phase}

namespace Split

variable (t : p.Split k)

def color : Bool → p.region.Tile → Prop
  | false => t.P
  | true => Neg t.P

theorem bond (i : Bool) : p.Bonded (t.color i) := by
  cases i
  · exact t.cert
  · exact p.region.other t.cert

noncomputable def piece (i : Bool) := p.sectionOf (t.bond i)

theorem size (i : Bool) : (t.piece i).h = p.G.darts.count (p.region.keep (t.color i)) := rfl

theorem monotone (i : Bool) : (t.piece i).h ≤ p.h :=
  p.G.darts.bound _

theorem cost_both (i : Bool) : p.region.boundary p.G (t.color i) ≤ p.jump := by
  cases i with
  | false => exact t.cost
  | true => rw [color,p.region.reverse_bound]; exact t.cost

theorem total_size :
    (t.piece false).h + (t.piece true).h ≤ p.h + 2*p.jump :=
  Nat.le_trans (p.region.sum_darts p.G t.P)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.cost) _)

theorem total_marks :
    (t.piece false).marks + (t.piece true).marks ≤ p.marks + 2*p.jump :=
  Nat.le_trans (p.region.sum_ports p.G t.cert)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.cost) _)

theorem count_holes (i : Bool) : (t.piece i).holes ≤ p.holes+1 :=
  p.region.hole_limit p.G (t.bond i) _

theorem half (i : Bool) :
    12*p.region.share p.G (t.color i) k ≤ 11*p.load k + 12 := by
  cases i
  · exact t.left
  · exact t.right

theorem share_h (i : Bool) :
    (t.piece i).h ≤ p.region.share p.G (t.color i) .size + p.jump :=
  Nat.le_trans (p.region.cost_darts p.G _) (Nat.add_le_add_left (t.cost_both i) _)

theorem share_m (i : Bool) :
    (t.piece i).marks ≤ p.region.share p.G (t.color i) .marks + p.jump :=
  Nat.le_trans (p.region.cost_ports p.G (t.bond i)) (Nat.add_le_add_left (t.cost_both i) _)

theorem share_f (i : Bool) :
    (t.piece i).holes ≤ p.region.share p.G (t.color i) .holes + 1 :=
  p.region.cost_holes p.G (t.bond i)

theorem volume (t : p.Split .size) (i : Bool) :
    12*(t.piece i).h ≤ 11*p.h + 12 + 12*p.jump := by
  have h := t.half i
  change _ ≤ 11*p.h + 12 at h
  have := t.share_h i
  omega

theorem boundary (t : p.Split .marks) (i : Bool) :
    12*(t.piece i).marks ≤ 11*p.marks + 12 + 12*p.jump := by
  have h := t.half i
  change _ ≤ 11*p.marks + 12 at h
  have := t.share_m i
  omega

theorem holes (t : p.Split .holes) (i : Bool) :
    12*(t.piece i).holes ≤ 11*p.holes + 24 := by
  have h := t.half i
  change _ ≤ 11*p.holes + 12 at h
  have := t.share_f i
  omega

end Split
end Piece

def next : Phase → Phase
  | .size => .marks
  | .marks => .holes
  | .holes => .size

def room : Phase → Nat
  | .size => 48
  | .marks => 49
  | .holes => 50

theorem holes {p : Piece} {k : Phase} (t : p.Split k) (i : Bool) (b : p.holes ≤ room k) :
    (t.piece i).holes ≤ room (next k) := by
  have := t.count_holes i
  cases k with
  | holes =>
    have := t.holes i
    simp only [next,room] at *
    omega
  | size | marks => simp only [next,room] at *; omega

end Planar.QPiece
