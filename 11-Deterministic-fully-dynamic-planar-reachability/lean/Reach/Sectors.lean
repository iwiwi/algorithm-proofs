module
public import Reach.PivotOut

@[expose] public section

/-! Sector scans use only minima at terminal vertices. Positions
are the indices in the current subsequence, starting at zero. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def seed (pos : Nat → Nat) (v : List Nat) (a b : Nat) :=
  ((List.range v.length).filter (fun i => decide (a ≤ i ∧ i < b))).map
    (fun i => (i,localPos pos v i))

theorem seed_order (pos v a b) : ordered (seed pos v a b) := by
  unfold ordered seed
  rw [List.pairwise_map]
  exact List.pairwise_le_range.filter _

theorem seed_count (pos v a b) : (seed pos v a b).length ≤ v.length := by
  unfold seed
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

def sector (l : List Arc) (pos : Nat → Nat) (v : List Nat) (a b : Nat) : Nat → Option Nat :=
  let f := (backward l (seed pos v a b)).owner
  fun i => f (localPos pos v i)

abbrev Slice (R : Fin n → Row) (a b i y : Nat) :=
  ∃ q : Fin n, q.val = i ∧ a ≤ y ∧ y < b ∧ R q y

structure Hits (R : Fin n → Row) (a b : Nat) (F : Nat → Option Nat) : Prop where
  exact : ∀ i x, i < n → F i = some x → Slice R a b i x
  min : ∀ i y, Slice R a b i y → ∃ x, F i = some x ∧ x ≤ y

abbrev FamilyOn (H : Rel Nat) (pos : Nat → Nat) (v : List Nat) :=
  Real H (localPos pos v) v.length

theorem seed_iff (g : Agrees H pos v l) (u : i < v.length) :
    reaches (present l) (seed pos v a b) (localPos pos v i) y ↔
    Slice (FamilyOn H pos v) a b i y := by
  simp only [reaches,seed,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨j,⟨d,h,t⟩,rfl,rfl⟩,q⟩
    exact ⟨⟨_,u⟩,rfl,h,t,d,(g _ _ (point_mem u) (point_mem d)).mp q⟩
  rintro ⟨m,rfl,h,t,d,q⟩
  exact ⟨_,⟨y,⟨d,h,t⟩,rfl,rfl⟩,(g _ _ (point_mem u) (point_mem d)).mpr q⟩

theorem sector_hits (g : Agrees H pos v l) (a b : Nat) :
    Hits (FamilyOn H pos v) a b (sector l pos v a b) := by
  have r := (retrieve l (seed_order pos v a b)).2
  refine ⟨fun _ _ u e => (seed_iff g u).mp (reaches_iff.mpr (r.1 _ _ e)),?_⟩
  intro i y s
  have u : i < v.length := by obtain ⟨q,rfl,_⟩ := s; exact q.isLt
  obtain ⟨j,m,t⟩ := r.2 _ _ (reaches_iff.mp ((seed_iff g u).mpr s))
  exact ⟨j,t,m⟩

end Reach.Brush
