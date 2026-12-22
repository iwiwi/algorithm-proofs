module

public import RangeMode.AgFindFreq

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

variable {I : Type} {e : Env I} {p : I → Ladder.Span}
  {m : I → Mem} {x y : I → Nat} {A : I → List Nat}

theorem findEnds (h : PathStats e (fun i => (p i).z)) (hu : Know e (fun i => (p i).u))
    (hm : Reader e m) (hx : Know e x) (hy : Word e y)
    (ha : ∀ i, Agrees (p i).z.lc (m i) ((p i).z.table (A i)))
    (ho : ∀ i, x i≤y i) (hj : ∀ i, y i < (p i).Q)
    (hz : Know e (fun i => ((p i).seek (m i) (x i) (y i)).val.freq)) :
    Know e (fun i => ((p i).seek (m i) (x i) (y i)).val.left) ∧
    Know e (fun i => ((p i).seek (m i) (x i) (y i)).val.right) := by
  have hh := (hx.div hu).add h.room.one (h.size.le fun i =>
    Ladder.Span.covers (Nat.lt_of_le_of_lt (ho i) (hj i)))
  have hi i := (Ladder.Span.seek_ok (ho i) (hj i) (ha i)).inside
  constructor
  · have hl := Addr.zeroIf hz hx.addr (hh.capProduct hu h.room)
    exact (hl.congr (fun i => (seek_parts (p i) (m i) (x i) (y i)).1.symm)).know
      (hy.le fun i => Nat.le_trans (hi i).2.1 (hi i).2.2)
  have hr := Addr.zeroIf hz hx.addr ((h.read hm hh hz).mul hu.addr h.room)
  exact (hr.congr (fun i => (seek_parts (p i) (m i) (x i) (y i)).2.symm)).know
    (hy.le fun i => (hi i).2.2)

variable {a : I → Band.Params} {j l : I → Nat}

theorem levelPath (a : Band.Params) (j : Nat) (hj : j≤a.u) :
    (a.level j).p=a.span j hj := by
  rcases Nat.eq_or_lt_of_le hj with h|h
  · subst j; rw [a.last_eq]; rfl
  rw [Band.Params.level,dite_eq_left h]; rfl

theorem levelCourse (a : Band.Params) (j : Nat) (hj : j≤a.u) :
    (a.level j).p.z=a.course j := by rw [levelPath a j hj]; rfl

theorem Scalars.doubleIndex (h : Scalars e a) (hj : Know e j) (hi : ∀ i, j i≤(a i).u) :
    Know e (fun i => 2*j i) :=
  h.room.two.mul hj (h.logWord (by
    intro i
    have := hi i
    have := (a i).distance
    have := (a i).ord
    unfold Band.Params.L; omega))

theorem Scalars.path (h : Scalars e a) (hj : Know e j) (hi : ∀ i, j i≤(a i).u) :
    PathStats e (fun i => ((a i).level (j i)).p.z) := by
  have hq := h.cuts hj hi
  have hn := ((h.q.sub h.v).sub h.r).sub (h.doubleIndex hj hi)
  rw [show (fun i => ((a i).level (j i)).p.z)=(fun i => (a i).course (j i)) from
    funext (fun i => levelCourse (a i) (j i) (hi i))]
  refine ⟨h.room,hq,h.t,hn,h.nat ?_,h.word ?_⟩
  · intro i
    change (a i).cuts (j i)≤_
    exact Nat.le_trans (Nat.le_mul_of_pos_right _
      (show 0 < (a i).stride (j i) from Nat.pow_pos (by decide)))
      (by rw [(a i).cut_eq (hi i)]; exact (a i).QN)
  intro i
  apply within
  change (a i).q-(a i).v-(a i).r-2*j i+1 ≤ 19*(a i).L
  have := (a i).ord
  have := (a i).distance
  unfold Band.Params.L; omega

theorem Scalars.levelStride (h : Scalars e a) (hj : Know e j) (hi : ∀ i, j i≤(a i).u) :
    Know e (fun i => ((a i).level (j i)).p.u) :=
  (h.stride hj).congr (fun i => by rw [levelPath _ _ (hi i)]; rfl)

theorem Scalars.frequency (h : Scalars e a) (hj : Know e j) (hi : ∀ i, j i≤(a i).u) :
    Know e (fun i => (a i).stack.F (j i)) := (h.path hj hi).F

end RangeMode.AG
