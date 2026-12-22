module
public import Planar.SBandRun

@[expose] public section

namespace Planar.SCPU.Rect
open QFast QBox QCircuit Credit
variable {V T A B : Type} {R S : List (Rect T V)} {M N : T → V → V → Prop}
    {d : T → V → V → Nat} {t : T}
    {X Y : List Nat} {x y : Nat → V} {p : Plane} {Z : List Box}

def holds (r : Rect T V) (t : T) (x y : V) := r.id = t ∧ x ∈ r.row ∧ y ∈ r.col

structure Tiling (d : T → V → V → Nat) (R : List (Rect T V)) (M : T → V → V → Prop) : Prop where
  ok : ∀ r ∈ R, r.nice d ∧ r.full
  all : ∀ t x y, (∃ r ∈ R, r.holds t x y) ↔ M t x y

theorem Tiling.member (u : Tiling d R M) {r} (m : r ∈ R) {x y}
    (a : x ∈ r.row) (b : y ∈ r.col) : M r.id x y :=
  (u.all ..).mp ⟨r,m,rfl,a,b⟩

theorem Tiling.cover (u : Tiling d R M) :
    Cover d R (fun x y a => ∃ t, M t x y ∧ d t x y = a) := by
  refine ⟨u.ok,?_⟩
  intro x y a
  constructor
  · rintro ⟨r,m,h,k,c⟩;exact ⟨_,u.member m h k,c⟩
  · rintro ⟨t,b,c⟩
    obtain ⟨r,m,rfl,h,k⟩ := (u.all t x y).mpr b
    exact ⟨r,m,h,k,c⟩

theorem Tiling.change (u : Tiling d R M) (q : ∀ t x y, M t x y ↔ N t x y) :
    Tiling d R N := ⟨u.ok, fun t x y => (u.all ..).trans (q t x y)⟩

theorem Tiling.merge (u : Tiling d R M) (v : Tiling d S N) :
    Tiling d (R++S) (fun t x y => M t x y ∨ N t x y) := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (u.ok _) (v.ok _),?_⟩
  intro t x y; simp only [List.mem_append,←u.all,←v.all];grind

theorem Tiling.flip (u : Tiling d R M) :
    Tiling (fun t x y => d t y x) (R.map Rect.flip) (fun t x y => M t y x) := by
  constructor
  · intro r h;obtain ⟨z,a,rfl⟩ := List.mem_map.mp h
    exact ⟨(u.ok _ a).1.flip,(u.ok _ a).2.symm⟩
  intro t x y
  simp only [←u.all,List.mem_map,holds]
  constructor
  · rintro ⟨_,⟨z,m,rfl⟩,q,v,w⟩;exact ⟨z,m,q,w,v⟩
  · rintro ⟨z,m,q,v,w⟩;exact ⟨_,⟨z,m,rfl⟩,q,w,v⟩

theorem Tiling.join {L : List A} {F : A → List (Rect T V)} {P : A → T → V → V → Prop}
    (u : ∀ i ∈ L, Tiling d (F i) (P i)) :
    Tiling d (L.flatMap F) (fun t x y => ∃ i ∈ L, P i t x y) := by
  constructor
  · intro r h;obtain ⟨i,a,m⟩ := List.mem_flatMap.mp h;exact (u i a).ok _ m
  intro t x y
  constructor
  · rintro ⟨r,h,q⟩;obtain ⟨i,a,m⟩ := List.mem_flatMap.mp h
    exact ⟨i,a,((u i a).all ..).mp ⟨_,m,q⟩⟩
  · rintro ⟨i,a,h⟩;obtain ⟨r,m,q⟩ := ((u i a).all ..).mpr h
    exact ⟨r,List.mem_flatMap.mpr ⟨_,a,m⟩,q⟩

theorem Tiling.push (u : Tiling d R M) (f : V → B) (a : T → A)
    (p : A → B → B → Nat) (same : ∀ t x y, M t x y → p (a t) (f x) (f y) = d t x y) :
    Tiling p (R.map (Rect.push f a))
      (fun t x y => ∃ j v w, a j = t ∧ f v = x ∧ f w = y ∧ M j v w) := by
  constructor
  · intro r h;obtain ⟨z,b,rfl⟩ := List.mem_map.mp h
    refine ⟨(u.ok _ b).1.push f a p (fun _ q _ w => same _ _ _ (u.member b q w)),?_⟩
    simpa [full,Rect.push] using (u.ok _ b).2
  intro t x y
  constructor
  · rintro ⟨r,h,j,v,w⟩;obtain ⟨z,b,rfl⟩ := List.mem_map.mp h
    obtain ⟨v',c,rfl⟩ := List.mem_map.mp v
    obtain ⟨w',g,rfl⟩ := List.mem_map.mp w
    exact ⟨_,_,_,j,rfl,rfl,u.member b c g⟩
  · rintro ⟨j,v,w,rfl,rfl,rfl,h⟩
    obtain ⟨z,b,rfl,c,g⟩ := (u.all ..).mpr h
    exact ⟨_,List.mem_map.mpr ⟨z,b,rfl⟩,rfl,List.mem_map.mpr ⟨v,c,rfl⟩,List.mem_map.mpr ⟨w,g,rfl⟩⟩

theorem cleaned (ok : ∀ r ∈ R, r.nice d)
    (c : ∀ t x y, (∃ r ∈ R, r.holds t x y) ↔ M t x y) : Tiling d (clean R) M := by
  refine ⟨fun r h => ⟨ok r (mem_clean.mp h).1,(mem_clean.mp h).2⟩,?_⟩
  intro t x y;rw [←c]
  constructor
  · rintro ⟨r,h,q⟩;exact ⟨r,(mem_clean.mp h).1,q⟩
  · rintro ⟨r,h,q⟩
    refine ⟨r,mem_clean.mpr ⟨h,?_⟩,q⟩
    exact ⟨List.length_pos_of_mem q.2.1,List.length_pos_of_mem q.2.2⟩

def axis (x : Nat → V) (X : List Nat) := (QFast.order X).map x
def fromBox (t : T) (x y : Nat → V) (z : Box) : Rect T V :=
  ⟨t,axis x z.rows,axis y z.cols⟩
def carve (t : T) (x y : Nat → V) (Z : List Box) := clean (Z.map (fromBox t x y))

theorem axis_length (x : Nat → V) (X : List Nat) : (axis x X).length = X.length := by
  simp [axis,QFast.order]

theorem axis_at {i : Nat} (h : i < (axis x X).length) :
    (axis x X)[i] = x (position X i) := by
  have q : i < (QFast.order X).length := by simpa [axis] using h
  simp [axis,position,q]
theorem axis_mem {v : V} : v ∈ axis x X ↔ points x X v := by
  simp [axis,points,QFast.order]

theorem carve_grid (t : T) (x y : Nat → V) (Z : List Box) :
    volume (carve t x y Z) ≤ weight Z := by
  apply Nat.le_trans (clean_small _)
  rw [volume,total_map,weight]
  exact Nat.le_of_eq (total_congr _ _ _ (by intro i _;simp [fromBox,dim,Box.dim,axis_length]))

theorem carved (h : QBox.Cover X Y p Z)
    (v : ∀ z ∈ Z, AntiMonge z (fun i j => d t (x i) (y j))) :
    Tiling d (carve t x y Z) (fun a u w => t = a ∧ points x X u ∧ points y Y w) := by
  apply cleaned
  · intro r m;obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
    intro i j k l a b c g
    simp only [fromBox,axis_at]
    simp only [fromBox,axis_length] at b g
    have q := rect_monge (v z u) a b c g
    dsimp only [Tile.score,rect] at q
    omega
  intro a u w
  constructor
  · rintro ⟨r,m,rfl,j,k⟩;obtain ⟨z,q,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,e,rfl⟩ := axis_mem.mp j
    obtain ⟨l,f,rfl⟩ := axis_mem.mp k
    exact ⟨rfl,⟨_,(h.inside _ q).1 e,rfl⟩,⟨_,(h.inside _ q).2 f,rfl⟩⟩
  · rintro ⟨rfl,⟨i,j,rfl⟩,⟨l,k,rfl⟩⟩
    obtain ⟨z,m,e,f⟩ := h.complete _ j _ k
    exact ⟨_,List.mem_map.mpr ⟨z,m,rfl⟩,rfl,axis_mem.mpr ⟨i,e,rfl⟩,axis_mem.mpr ⟨l,f,rfl⟩⟩

end Planar.SCPU.Rect
