module
public import Planar.QExtract

@[expose] public section

namespace Planar.QFast
open Planar.QCircuit Planar.QMinimum Planar.Credit

abbrev Relation (V : Type) := V → V → Nat → Prop

def Product {V : Type} (A B : V → Prop) (d : V → V → Nat) : Relation V :=
  fun x y c => A x ∧ B y ∧ d x y = c

def Tile.dim {V : Type} (t : Tile V) := t.n+t.m
def Tile.full {V : Type} (t : Tile V) := 0 < t.n ∧ 0 < t.m

abbrev Tiles (V : Type) := List (Tile V)

def grid {V : Type} (T : Tiles V) := total Tile.dim T

structure Represents {V : Type} (T : Tiles V) (R : Relation V) : Prop where
  nice : ∀ t ∈ T, t.nice ∧ t.full
  covers : ∀ x y c, (∃ t ∈ T, t.edge x y c) ↔ R x y c

variable {V W J : Type} {T U : Tiles V} {R S : Relation V} {x y : V} {c H : Nat}

theorem Represents.cost (p : Represents T R) : T.length ≤ grid T := by
  have q := total_le T (fun _ => 1) Tile.dim (by
    intro t h;obtain ⟨a,b⟩ := (p.nice t h).2;dsimp only [Tile.dim];omega)
  rwa [total_const,Nat.one_mul] at q

theorem Represents.change (p : Represents T R) (q : ∀ x y c, R x y c ↔ S x y c) :
    Represents T S := ⟨p.nice,fun x y c => (p.covers x y c).trans (q x y c)⟩

theorem Represents.merge (p : Represents T R) (q : Represents U S) :
    Represents (T++U) (fun x y c => R x y c ∨ S x y c) := by
  constructor
  · intro t h
    exact (List.mem_append.mp h).elim (p.nice _) (q.nice _)
  · intro x y c
    simp only [List.mem_append,←p.covers,←q.covers]
    grind

theorem grid_append (T U : Tiles V) : grid (T++U) = grid T+grid U :=
  QPiece.total_append ..

theorem together {L : List J} {G : J → Tiles V} {F : J → Relation V}
    (h : ∀ i ∈ L, Represents (G i) (F i)) :
    Represents (L.flatMap G) (fun x y c => ∃ i ∈ L, F i x y c) := by
  constructor
  · intro t u
    obtain ⟨i,m,x⟩ := List.mem_flatMap.mp u
    exact (h i m).nice _ x
  · intro x y c
    constructor
    · rintro ⟨t,u,p⟩
      obtain ⟨i,m,v⟩ := List.mem_flatMap.mp u
      exact ⟨i,m,((h i m).covers _ _ _).mp ⟨t,v,p⟩⟩
    · rintro ⟨i,m,p⟩
      obtain ⟨t,u,v⟩ := ((h i m).covers _ _ _).mpr p
      exact ⟨t,List.mem_flatMap.mpr ⟨i,m,u⟩,v⟩

theorem grid_total (L : List J) (G : J → Tiles V) :
    grid (L.flatMap G) = total (fun i => grid (G i)) L := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.flatMap_cons,grid_append,total,ih]

def Tile.reverse (t : Tile V) : Tile V := ⟨t.m,t.n,t.col,t.row,fun i j => t.price j i⟩
def Tile.push (f : V → W) (t : Tile V) : Tile W :=
  ⟨t.n,t.m,fun i => f (t.row i),fun j => f (t.col j),t.price⟩

theorem Represents.reverse (p : Represents T R) :
    Represents (T.map Tile.reverse) (fun x y c => R y x c) := by
  constructor
  · intro t m
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,v⟩ := p.nice _ u
    exact ⟨Monge.transpose q,v.symm⟩
  · intro x y c
    rw [←p.covers]
    constructor
    · rintro ⟨t,m,i,j,h,b,e,f,g⟩
      obtain ⟨s,u,rfl⟩ := List.mem_map.mp m
      exact ⟨s,u,j,i,b,h,f,e,g⟩
    · rintro ⟨t,m,i,j,h,b,e,f,g⟩
      exact ⟨_,List.mem_map.mpr ⟨t,m,rfl⟩,j,i,b,h,f,e,g⟩

theorem grid_reverse (T : Tiles V) : grid (T.map Tile.reverse) = grid T := by
  unfold grid
  rw [total_map]
  exact total_congr _ _ _ (fun _ _ => Nat.add_comm _ _)

theorem Represents.push (p : Represents T R) (f : V → W) :
    Represents (T.map (Tile.push f)) (fun x y c => ∃ a b, f a = x ∧ f b = y ∧ R a b c) := by
  constructor
  · intro t m
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    exact (p.nice _ u).imp id id
  · intro x y c
    constructor
    · rintro ⟨t,m,i,j,h,b,e,g,w⟩
      obtain ⟨s,u,rfl⟩ := List.mem_map.mp m
      exact ⟨_,_,e,g,(p.covers _ _ _).mp ⟨_,u,i,j,h,b,rfl,rfl,w⟩⟩
    · rintro ⟨a,b,rfl,rfl,proof⟩
      obtain ⟨t,m,i,j,h,u,rfl,rfl,w⟩ := (p.covers _ _ _).mpr proof
      exact ⟨_,List.mem_map.mpr ⟨t,m,rfl⟩,i,j,h,u,rfl,rfl,w⟩

theorem grid_push (T : Tiles V) (f : V → W) : grid (T.map (Tile.push f)) = grid T :=
  total_map ..

def keep (T : Tiles V) := T.filter fun t => decide (0 < t.n ∧ 0 < t.m)

theorem represented (good : ∀ t ∈ T, t.nice) :
    Represents (keep T) (fun x y c => ∃ t ∈ T, t.edge x y c) := by
  constructor
  · intro t h
    obtain ⟨m,v⟩ := List.mem_filter.mp h
    unfold keep at h;exact ⟨good _ m,show 0 < t.n ∧ 0 < t.m from of_decide_eq_true v⟩
  · intro x y c
    constructor
    · rintro ⟨t,h,g⟩
      exact ⟨t,(List.mem_filter.mp h).1,g⟩
    · rintro ⟨t,m,q⟩
      refine ⟨t,List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩,q⟩
      obtain ⟨i,j,h,u,_⟩ := q;omega

theorem grid_keep (T : Tiles V) : grid (keep T) ≤ grid T := by
  unfold grid keep
  induction T with
  | nil => exact Nat.le_refl _
  | cons t T ih =>
    rw [List.filter_cons,total]
    split
    · rw [total];omega
    · omega

end Planar.QFast
