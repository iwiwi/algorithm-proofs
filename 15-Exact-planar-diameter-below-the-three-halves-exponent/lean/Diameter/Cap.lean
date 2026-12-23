module

public import Diameter.Enumeration

@[expose] public section

/-!
# Capping every hole with a star

Only the finite indices change. All the incidence functions have
constant-size definitions in terms of stored tables.
-/

namespace Diameter

open Planar.QCircuit Planar.QPiece Planar.Credit Layout Cycles

namespace Enumeration

variable {X : Type} {n m : Nat}

theorem vary (I : Index X n) (J : Index X m) : I.list.Perm J.list :=
  perm_of_unique I.unique J.unique (fun x => ⟨fun _ => J.all x,fun _ => I.all x⟩)

theorem weights (I : Index X n) (J : Index X m) (w : X → Nat) :
    I.weight w = J.weight w := total_perm (vary I J) _

theorem mass (I : Index X n) (J : Index X m) (w : X → Nat) (P : X → Prop) :
    I.mass w P = J.mass w P := total_perm (vary I J) _

theorem counts (I : Index X n) (J : Index X m) (P : X → Prop) :
    I.count P = J.count P := mass I J _ _

end Enumeration

structure Decor (p : Piece) where
  start : p.D
  tag : p.F → Bool
  tagged : ∀ x, tag x ↔ p.region.hole x

namespace Decor

open Layout.Region.Ray
variable {p : Piece} {k : Nat} (s : Decor p)

def port (d : p.D) := s.tag (p.face d)

theorem marked (d : p.D) : s.port d ↔ p.region.port d := s.tagged _

def enter (d : p.D) : p.region.Ray :=
  if e : s.port d then up ⟨d,(s.marked _).mp e⟩ else edge d

def rotate : p.region.Ray → p.region.Ray
  | edge d => s.enter (p.A.rot d)
  | up x => edge x.val
  | down x => down (p.region.earlier x)

def fan : Layout p.region.Hub p.region.Ray :=
  ⟨p.region.node,p.region.reverse,s.rotate⟩

theorem fan_eq : s.fan = p.region.fan := by
  have u : s.enter = p.region.entry := by
    funext d
    unfold enter Region.entry
    split
    next h => rw [dite_eq_left ((s.marked d).mp h)]
    next h => rw [dite_eq_right (mt (s.marked d).mpr h)]
  have z : s.rotate = p.region.turn := by
    funext d
    cases d <;> simp [rotate,Region.turn,u]
  rw [fan,Region.fan,z]

def assign (d : p.D) : p.region.Tile :=
  if e : s.port d then .inr ⟨d,(s.marked _).mp e⟩
  else .inl ⟨p.face d,mt (s.marked _).mpr e⟩

theorem assign_eq : s.assign = p.region.base := by
  funext d
  unfold assign Region.base
  split
  next h => rw [dite_eq_left ((s.marked d).mp h)]
  next h => rw [dite_eq_right (mt (s.marked d).mpr h)]

def tile : p.region.Ray → p.region.Tile
  | edge d => s.assign d
  | up x => .inr (p.region.earlier x)
  | down x => .inr x

theorem tile_eq : s.tile = p.region.tile := by
  funext r
  cases r <;> simp [tile,Region.tile,s.assign_eq]

structure Cap (p : Piece) where
  hubs : Enumeration p.region.Hub
  rays : Enumeration p.region.Ray
  tiles : Enumeration p.region.Tile

def rays (p : Piece) (t : Enumeration p.region.Port) : Enumeration p.region.Ray :=
  ⟨_,(p.G.darts.sum (t.ix.sum t.ix)).change
    (fun r => match r with
      | edge d => .inl d
      | up v => .inr (.inl v)
      | down v => .inr (.inr v))
    (fun r => match r with
      | .inl d => edge d
      | .inr (.inl v) => up v
      | .inr (.inr v) => down v)
    (by intro d; cases d <;> rfl)
    (by rintro (d|v|v) <;> rfl)⟩

def cap (size : p.h ≤ 2^k) : Meter (Cap p) :=
  let a := Enumeration.filtered p.G.faces s.tag s.tagged (Nat.le_trans p.faces size)
  let b := Enumeration.filtered p.G.faces (fun x => !s.tag x) (P:=Layout.Neg p.region.hole)
    (fun x => by simp [Layout.Neg,←s.tagged]) (Nat.le_trans p.faces size)
  let t := Enumeration.filtered p.G.darts s.port s.marked size
  ⟨⟨⟨_,p.G.vertices.sum a.out.ix⟩,rays p t.out,⟨_,b.out.ix.sum t.out.ix⟩⟩,
    a.work+b.work+t.work+9⟩

theorem cap_cost (size : p.h ≤ 2^k) : (s.cap size).work ≤
    2*Enumeration.fee p.f k+Enumeration.fee p.h k+9 := by
  rw [Nat.two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Enumeration.filtered_cost _ _ _ _)
      (Enumeration.filtered_cost _ _ _ _)) (Enumeration.filtered_cost _ _ _ _)) _

def data (c : Cap p) : Separator.Data p.region.Hub p.region.Ray p.region.Tile
    c.hubs.n c.rays.n c.tiles.n := ⟨s.fan,s.tile,c.hubs.ix,c.rays.ix,c.tiles.ix⟩

theorem sizes (c : Cap p) : c.hubs.n ≤ 2*p.h ∧ c.rays.n ≤ 3*p.h ∧ c.tiles.n ≤ 2*p.h := by
  rw [c.hubs.ix.equal (p.region.vertices p.G),c.rays.ix.equal (p.region.rays p.G),
    c.tiles.ix.equal (p.region.tiles p.G)]
  have := p.G.faces.bound p.region.hole
  have := p.G.faces.bound (Layout.Neg p.region.hole)
  have := p.G.darts.bound p.region.port
  have := p.vertices
  have := p.faces
  omega

end Decor
end Diameter
