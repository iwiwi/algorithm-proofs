module
public import Planar.QTiling

@[expose] public section

namespace Planar.QFast
open Planar.QBox Planar.QCircuit Planar.QCircuit.Layout Planar.Credit
variable {V D F : Type} {X Y : List Nat} {i j a n h f m g : Nat}

def order (L : List Nat) := L.mergeSort fun i j => decide (i ≤ j)

def position (L : List Nat) (i : Nat) := (order L)[i]?.getD 0

theorem position_mem (u : i < X.length) : position X i ∈ X := by
  have l : i < (order X).length := by simpa [order] using u
  rw [position,List.getElem?_eq_getElem l]
  exact List.mem_mergeSort.mp (List.getElem_mem l)

theorem position_hit (u : a ∈ X) : ∃ i < X.length, position X i = a := by
  have q : a ∈ order X := List.mem_mergeSort.mpr u
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp q
  exact ⟨i,by simpa [order] using h,by rw [position,List.getElem?_eq_getElem h];exact e⟩

theorem position_mono (t : i < j) (u : j < X.length) :
    position X i ≤ position X j := by
  have l : j < (order X).length := by simpa [order] using u
  have o : List.Pairwise (fun i j => decide (i ≤ j) = true) (order X) :=
    List.pairwise_mergeSort (le:=fun i j => decide (i ≤ j))
      (by simp;intros;omega) (by simp;intros;omega) _
  rw [position,position,List.getElem?_eq_getElem l,List.getElem?_eq_getElem (Nat.lt_trans t l)]
  exact of_decide_eq_true (List.pairwise_iff_getElem.mp o _ _ _ _ t)

def rect (x y : Nat → V) (d : V → V → Nat) (r : Box) : Tile V :=
  ⟨r.rows.length,r.cols.length,fun i => x (position r.rows i),fun j => y (position r.cols j),
    fun i j => d (x (position r.rows i)) (y (position r.cols j))⟩

variable {d : V → V → Nat} {x y : Nat → V} {r : Box}

theorem rect_monge (p : AntiMonge r (fun i j => d (x i) (y j))) : (rect x y d r).nice := by
  intro i j k l lt b st c
  change j < r.rows.length at b
  change l < r.cols.length at c
  dsimp only [Tile.score,rect]
  rcases Nat.eq_or_lt_of_le (position_mono lt b) with e|e
  · rw [e];omega
  rcases Nat.eq_or_lt_of_le (position_mono st c) with w|w
  · rw [w];omega
  have := p _ (position_mem (Nat.lt_trans lt b)) _ (position_mem b) e
    _ (position_mem (Nat.lt_trans st c)) _ (position_mem c) w
  dsimp only at this
  omega

def points (x : Nat → V) (X : List Nat) (v : V) := ∃ i ∈ X, x i = v

def make (x y : Nat → V) (d : V → V → Nat) (R : List Box) :=
  keep (R.map (rect x y d))

theorem made {p : Plane} {R : List Box} (u : Cover X Y p R)
    (v : ∀ r ∈ R, AntiMonge r (fun i j => d (x i) (y j))) :
    Represents (make x y d R) (Product (points x X) (points y Y) d) := by
  apply Represents.change (represented (by
    intro t m;obtain ⟨r,z,rfl⟩ := List.mem_map.mp m
    exact rect_monge (v r z)))
  intro s t c
  constructor
  · rintro ⟨z,m,i,j,a,b,rfl,rfl,rfl⟩
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,k⟩ := u.inside _ h
    exact ⟨⟨_,l (position_mem a),rfl⟩,⟨_,k (position_mem b),rfl⟩,rfl⟩
  · rintro ⟨⟨i,a,rfl⟩,⟨j,b,rfl⟩,rfl⟩
    obtain ⟨r,z,h,w⟩ := u.complete _ a _ b
    obtain ⟨l,k,e⟩ := position_hit h
    obtain ⟨s,t,f⟩ := position_hit w
    exact ⟨rect x y d r,List.mem_map.mpr ⟨r,z,rfl⟩,l,s,k,t,congrArg x e,congrArg y f,
      (by simp [rect,e,f])⟩

theorem grid_make (x y : Nat → V) (d : V → V → Nat) (R : List Box) :
    grid (make x y d R) ≤ weight R := by
  refine Nat.le_trans (grid_keep _) (Nat.le_of_eq ?_)
  exact total_map ..

variable {A : Layout V D} {face : D → F} {w : D → Nat} (C : A.Model face n h f w d)
    (L : A.Listing face m) (R : A.Listing face g)

noncomputable def selfTiles (L : A.Listing face m) (d : V → V → Nat) (X : List Nat) :=
  make L.point L.point d (halves (depth m) X)

include C in
theorem same_face (q : inside X m) :
    Represents (selfTiles L d X) (Product (points L.point X) (points L.point X) d) ∧
    grid (selfTiles L d X) ≤ (m.log2+2)*(2*X.length) := by
  obtain ⟨u,v⟩ := diagonal_cover C L q
  exact ⟨made u (monge C u),Nat.le_trans (grid_make ..) v⟩

noncomputable def twoTiles (X Y : List Nat) :=
  make L.point R.point d (annulus C L R X Y)

theorem different_faces (ne : face L.first ≠ face R.first) (q : inside X m) (e : inside Y g) :
    Represents (twoTiles C L R X Y) (Product (points L.point X) (points R.point Y) d) ∧
    grid (twoTiles C L R X Y) ≤ 6*(g.log2+2)*(X.length+Y.length) := by
  obtain ⟨u,v⟩ := annulus_cover C L R ne q e
  exact ⟨made u (monge C u),Nat.le_trans (grid_make ..) v⟩

end Planar.QFast
