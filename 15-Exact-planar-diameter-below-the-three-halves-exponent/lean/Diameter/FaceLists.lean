module

public import Diameter.TreeEvents

@[expose] public section

/-!
# Constructing the dual-tree incidence records for every version
-/

namespace Diameter.Trees

open Planar.QCircuit Cluster Climb TimeLine Polygon

/-- The bounded faces in a fixed order, with their three darts. -/
structure Faces (D F : Type) where
  names : List F
  triple : F → D × D × D

def Faces.row (a : Faces D F) (x : F) : Row D F :=
  let p := a.triple x
  ⟨[p.1,p.2.1,p.2.2],.leaf x⟩

def Faces.rows (a : Faces D F) := a.names.map a.row

variable {V D F : Type} {B : Disk V D F} {a : Faces D F} {t : B.A.Tree}
  {b : (B.A.mirror B.face).Tree} {K : D → Nat} {k l r h : Nat}
  {jobs : Parents V D} {i : Nat} {d o : D}

structure Fits (B : Disk V D F) (a : Faces D F) : Prop where
  distinct : a.names.Nodup
  all : ∀ y, y ∈ a.names ↔ y ≠ B.out
  atFace : ∀ y, ∀ h : y ≠ B.out, let q := B.inside y h
    a.triple y = (q.x,q.y,q.z)

theorem Fits.occurs (fit : Fits B a) {y : F} (ne : y ≠ B.out) (d : D) :
    d ∈ (a.row y).rim ↔ B.face d = y := by
  have eq := fit.atFace y ne
  let q := B.inside y ne
  change a.triple y = (q.x,q.y,q.z) at eq
  simp only [Faces.row,eq,List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun u => u.elim (fun e => e.symm ▸ q.fx) (fun u =>
    u.elim (fun e => e.symm ▸ q.fy) (fun e => e.symm ▸ q.fz)),q.cover d⟩

theorem Fits.unique (fit : Fits B a) {y : F} (ne : y ≠ B.out) :
    (a.row y).rim.Nodup := by
  let q := B.inside y ne
  have eq : a.triple y = (q.x,q.y,q.z) := fit.atFace y ne
  simp [Faces.row,eq,q.xy,q.xz,q.yz]

theorem Fits.small (fit : Fits B a) : Masks.Small a.rows := by
  have clean {ys : List F} (nd : ys.Nodup) (sub : ys ⊆ a.names) :
      (darts (ys.map a.row)).Nodup := by
    induction ys with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
      have neq := (fit.all _).mp (sub (.head _))
      have small : xs ⊆ a.names := fun _ h => sub (.tail _ h)
      rw [List.map_cons,darts_cons,List.nodup_append]
      refine ⟨fit.unique neq,ih uniq small,?_⟩
      rintro d m e u rfl
      obtain ⟨q,h,t⟩ := mem_darts.mp u
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
      have eq := ((fit.occurs neq _).mp m).symm.trans
        ((fit.occurs ((fit.all _).mp (small mem)) _).mp t)
      exact miss (eq.symm ▸ mem)
  refine ⟨?_,clean fit.distinct (fun _ m => m)⟩
  intro x m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  exact Nat.le_refl _

theorem Fits.len (fit : Fits B a) : a.rows.length ≤ B.f := by
  have := fit.distinct.length_le_of_subset
    (show a.names ⊆ B.S.faces.list from fun _ _ => B.S.faces.all _)
  rw [B.S.faces.length] at this
  simpa [Faces.rows] using this

def Faces.corners (a : Faces D F) (A : Layout V D) : Corners F V := fun y =>
  let t := a.triple y
  ⟨(A.vertex t.1,A.vertex t.2.1,A.vertex t.2.2),4⟩

theorem Fits.correct (fit : Fits B a) {fee : Nat} (enough : 4 ≤ fee) :
    B.CornerData (a.corners B.A) fee := by
  intro y h
  simp only [Faces.corners,fit.atFace _ h,true_and]
  exact enough

def Exterior (B : Disk V D F) (t : B.A.Tree) (o : D) :=
  ∀ d, ¬t.on d → B.face d = B.out → d = o

theorem census (key : Keys K k) (fit : Fits B a) (p : Scheduled t jobs i)
    (ex : Exterior B t o) :
    Census B t o (Masks.remove K a.rows (now i (exclude B.A.rev jobs))) := by
  obtain ⟨u,root,pair⟩ := Layout.coTree B.S t B.out
  let node := fun x => Masks.mask (Masks.bit K (now i (exclude B.A.rev jobs))) (a.row x)
  refine ⟨u,node,a.names,pair,root,?_,?_,?_,?_⟩
  · constructor
    · intro y h d
      rw [root] at h
      dsimp only [node,Masks.mask]
      rw [List.mem_filter,fit.occurs h d,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Masks.bit_iff key,p.mem,←pair.rest]
      exact and_comm
    · exact fun _ _ => rfl
    · intro y h
      rw [root] at h
      dsimp only [node,Masks.mask]; exact (fit.unique h).filter _
    · intro y _; dsimp only [node,Masks.mask]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_refl 3)
  · exact ⟨fit.distinct,fun x => by rw [root]; exact fit.all x⟩
  · exact fun d e => ex d ((pair.rest d).mpr e)
  unfold Masks.remove Faces.rows
  rw [List.map_map]
  exact List.Perm.refl _

end Diameter.Trees
