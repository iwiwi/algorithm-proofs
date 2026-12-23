module

public import Diameter.Spokes

@[expose] public section

/-!
# A distance threshold using only comparisons against adjacent cells
-/

namespace Diameter

open Planar.QCircuit

abbrev Pairs := List (Nat × Nat)

def Adj (es : Pairs) (i j : Nat) := (i,j) ∈ es ∨ (j,i) ∈ es

variable {b m : Nat} {c : Cuts b m} {es : Pairs} {f : Fin b → Int}

def BestIn (c : Cuts b m) (i : Fin m) (f : Fin b → Int) (z : Int) :=
  (∃ x, c.Has x i ∧ f x = z) ∧ (∀ x, c.Has x i → z ≤ f x)

theorem BestIn.unique {i : Fin m} {z w : Int} (u : BestIn c i f z) (v : BestIn c i f w) :
    z = w := by
  obtain ⟨x,hx,rfl⟩ := u.1
  obtain ⟨y,hy,rfl⟩ := v.1
  exact Int.le_antisymm (u.2 y hy) (v.2 x hx)

def NeighborTests (c : Cuts b m) (es : Pairs) (f : Fin b → Int) (i : Fin m) (z : Int) :=
  ∀ j : Fin m, Adj es i.val j.val → ∀ x, c.Has x j → Ahead i.val j.val z (f x)

structure SparseCells (c : Cuts b m) (es : Pairs) (f : Fin b → Int) : Prop where
  simple : ∀ i : Fin m, ¬Adj es i.val i.val
  best : ∀ i, ∃ z, BestIn c i f z
  accepts : ∃ i z, BestIn c i f z ∧ NeighborTests c es f i z
  sound : ∀ i z, BestIn c i f z → NeighborTests c es f i z → ∀ j, z ≤ f j

theorem SparseCells.test (g : SparseCells c es f) {T bonus : Int} :
    (∀ x, T ≤ f x + bonus) ↔
    ∃ i z, BestIn c i f z ∧ T ≤ z + bonus ∧ NeighborTests c es f i z := by
  constructor
  · intro ok
    obtain ⟨i,z,u,v⟩ := g.accepts
    obtain ⟨x,_,rfl⟩ := u.1
    exact ⟨i,_,u,ok x,v⟩
  rintro ⟨i,z,u,h,v⟩ x
  have := g.sound i z u v x
  omega

namespace Fan

open Polygon Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {out : F}
  {l : Nat} {t : Strip D (Fin l) m} {p : Cuts.Placement b l} {a : Cuts.Table c}
  {hit : Fin l → Option (Fin b)} {w : D → Int} {E : Int} {v : Fin b → Int}
  {δ : Node V m → Node V m → Int} {C : Cells δ (site m c.pos) (· < m)}
  {y : V} {d : Fin b → Int}

variable (e : Attached t p a hit)
  (right : Right A t c.pos w (queryWeights hit v) E δ C es)
  (dist : ∀ x, Shortest (network A w) (location A t (p.put x)) y (d x))
include right

theorem symmetric (ok : (t.map A).Valid (t.label face out)) (i j : Nat) :
    Adj es i j ↔ C.Neighbor (t.map A) i j := by
  rw [Adj,right.links,right.links]
  constructor
  · exact fun q => q.elim And.right (fun u => C.neighbor_symm ok u.2)
  intro q
  rcases Nat.lt_or_gt_of_ne q.1 with l|l
  · exact .inl ⟨l,q⟩
  exact .inr ⟨l,C.neighbor_symm ok q⟩

include e dist

theorem exactBest (i : Fin m) :
    BestIn c i (fun x => v x + d x) (δ (site m c.pos i.val) (.inl y)-1) := by
  have s := right.scores _ i.isLt y
  have ei : point c.pos i.val = i := Fin.ext (point_ok _ _ i.isLt)
  rw [ei] at s
  constructor
  · obtain ⟨z,s,b,own,val,h,eq⟩ := s.hit
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp val
    obtain rfl := (e.finds ..).mp hx
    rw [e.owner] at own
    have := h.agree (dist x)
    exact ⟨x,a.owns.mp own,by dsimp only;omega⟩
  intro x mem
  have l : queryWeights hit v (p.put x) = some (1+v x) := by
    rw [queryWeights,(e.finds ..).mpr rfl]; rfl
  have := s.le (p.put x) _ _ ((e.owner x).trans (a.owns.mpr mem)) l (dist x).1
  dsimp only
  omega

theorem sparse (ok : (t.map A).Valid (t.label face out)) :
    SparseCells c es (fun x => v x + d x) := by
  let g := fun i : Fin m => δ (site m c.pos i.val) (.inl y)-1
  have best (i : Fin m) : BestIn c i (fun x => v x + d x) (g i) := exactBest e right dist i
  refine ⟨fun i a => ((symmetric (c:=c) right ok ..).mp a).1 rfl,
    fun i => ⟨g i,best i⟩,?_,?_⟩
  · let i : Fin m := ⟨C.color (.inl y),C.selected _⟩
    refine ⟨i,g i,best i,?_⟩
    intro j adj x mem
    have ne : i.val ≠ j.val := ((symmetric (c:=c) right ok ..).mp adj).1
    have win := C.beats (x:=.inl y) (i:=i.val) rfl (j:=j.val) j.isLt ne
    have le : g j ≤ v x + d x := (best j).2 x mem
    unfold g at *
    unfold Ahead at *
    dsimp only
    omega
  intro i z m1 tests x
  obtain rfl := m1.unique (best i)
  have win : C.color (.inl y) = i.val := by
    apply (C.via_neighbors right.metric (drawn ok _) (right.active _ i.isLt) _).mpr
    intro j n
    let u : Fin m := ⟨j,(C.neighbor_live n).2⟩
    obtain ⟨q,mq,hq⟩ := (best u).1
    have h := tests u ((symmetric (c:=c) right ok ..).mpr n) q mq
    change v q + d q = δ (site m c.pos j) (.inl y)-1 at hq
    change Ahead i.val j (δ (site m c.pos i.val) (.inl y)-1) (v q+d q) at h
    unfold Ahead at *
    omega
  have cap : g (a.owner x) ≤ v x + d x := (best _).2 _ (a.has _)
  by_cases eq : i = a.owner x
  · rw [eq];exact cap
  have lt := C.beats win (j:=(a.owner x).val) (a.owner x).isLt (fun e => eq (Fin.ext e))
  unfold g at *
  unfold Ahead at *
  omega

end Fan
end Diameter
