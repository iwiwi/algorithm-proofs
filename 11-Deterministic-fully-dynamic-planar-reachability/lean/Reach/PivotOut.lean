module
public import Reach.DraftRows

@[expose] public section

/-! Use local indices for pivot search, then translate to ambient
indices for the published block. The empty pivot has no targets. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def line (H : Rel Nat) (pos : Nat → Nat) (v : List Nat) (p : Option Nat) : Row :=
  match p with
  | none => fun _ => False
  | some i => fun j => j < v.length ∧ Path H (localPos pos v i) (localPos pos v j)

def indexOk (m : Nat) (p : Option Nat) := ∀ i, p = some i → i < m

theorem as_pivot {u} (d : indexOk v.length u) :
    Pivot (Real H (localPos pos v) v.length) (line H pos v u) := by
  cases u with
  | none => exact .inl fun _ e => e
  | some i => exact .inr ⟨⟨i,d i rfl⟩,rfl⟩

theorem on_line (H : Rel Nat) (pos : Nat → Nat) (v : List Nat) (i : Nat) :
    called v (line H pos v (some i)) y ↔ y ∈ v ∧ Path H (localPos pos v i) (pos y) := by
  constructor
  · rintro ⟨j,t,rfl,_,h⟩
    exact ⟨point_mem t,h⟩
  rintro ⟨m,h⟩
  obtain ⟨j,t,rfl⟩ := locate m
  exact ⟨j,t,rfl,t,h⟩

def emit (l : List Arc) (pos : Nat → Nat) (n : Nat) (v : List Nat) : Option Nat → Block
  | none => ⟨[],0,fun _ => none⟩
  | some i => draft l pos n (point v i) v

theorem written {p : Option Nat} (h : Family (Real H pos n)) (g : Agrees H pos v l)
    (q : Ordered n v) (d : indexOk v.length p) :
    Printed H pos n v (line H pos v p) (emit l pos n v p) := by
  classical
  cases p with
  | none =>
    refine ⟨⟨⟨by simp [emit],by simp [emit]⟩,by simp [emit],by simp [emit]⟩,?_,?_⟩
    · apply Eq.symm
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y m
      obtain ⟨_,_,_,_,e⟩ := (picked _ _).mp m
      exact e
    simp [serves,emit,called,line]
  | some i =>
    have m : point v i ∈ v := point_mem (d i rfl)
    refine ⟨draft_quality q _ _ _,?_,?_⟩
    · change mask _ _ _ _ = _
      unfold mask pick
      apply List.filter_congr
      intro x u
      apply Bool.eq_iff_iff.mpr
      simp [on_line,(Sparse.checked l (pos (point v i))).2,u,localPos,← g _ _ m u,present]
    intro x y
    rw [emit,draft_report h g q m,on_line]
    simp [localPos]; grind

end Reach.Brush
