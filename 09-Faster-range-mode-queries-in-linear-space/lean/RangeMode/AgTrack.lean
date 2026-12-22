module

public import RangeMode.AgSoonScan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Ladder

variable {I J : Type} {e : Env I} {g : Env J} {b : J → I}
  {a : I → Band.Params} {A : I → List Nat} {z : I → Path} {j k : I → Nat}

structure Track (e : Env I) (a : I → Band.Params) (z : I → Path) : Prop where
  B : Know e (fun i => (z i).B)
  q : Know e (fun i => (z i).q)
  F : Know e (fun i => (z i).F)
  bp : ∀ i, 0<(z i).B
  qp : ∀ i, 0<(z i).q
  cover : ∀ i, (z i).q*(z i).B=(a i).N
  span : ∀ i, (z i).t=(a i).t
  small : ∀ i, (z i).F≤(a i).N

theorem Track.pull (h : Track e a z) (hf : Refines e g b) :
    Track g (fun i => a (b i)) (fun i => z (b i)) :=
  ⟨h.B.pull hf,h.q.pull hf,h.F.pull hf,fun _ => h.bp _,fun _ => h.qp _,
    fun _ => h.cover _,fun _ => h.span _,fun _ => h.small _⟩

theorem Track.BN (h : Track e a z) (i : I) : (z i).B≤(a i).N :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (h.qp i)) (Nat.le_of_eq (h.cover i))

theorem Track.qN (h : Track e a z) (i : I) : (z i).q≤(a i).N :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (h.bp i)) (Nat.le_of_eq (h.cover i))

theorem courseCover (a : Band.Params) {j : Nat} (h : j≤a.u) :
    (a.course j).q*(a.course j).B=a.N := by
  change a.cuts j*(a.stride j*a.B)=a.N
  rw [←Nat.mul_assoc,a.cut_eq h,a.QB]

theorem course_pos (a : Band.Params) {j : Nat} (h : j≤a.u) :
    0<(a.course j).q ∧ 0<(a.course j).B :=
  by
    have hh := courseCover a h
    have := NN a
    constructor <;> apply Nat.pos_of_ne_zero <;> intro he <;> simp [he] at hh <;> omega

theorem Scalars.course (p : Scalars e a) (hj : Know e j) (hi : ∀ i, j i≤(a i).u) :
    Track e a (fun i => (a i).course (j i)) := by
  have hf := p.path hj hi
  rw [show (fun i => ((a i).level (j i)).p.z)=(fun i => (a i).course (j i)) from
    funext (fun i => levelCourse (a i) (j i) (hi i))] at hf
  refine ⟨(p.stride hj).mul p.B (p.nat ?_),hf.q,hf.F,fun _ => (course_pos _ (hi _)).2,
    fun _ => (course_pos _ (hi _)).1,fun _ => courseCover _ (hi _),fun _ => rfl,?_⟩
  · intro i
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (course_pos _ (hi i)).1)
      (Nat.le_of_eq (courseCover _ (hi i)))
  intro i
  apply Nat.le_trans _ (a i).QN
  change 2^((a i).q-(a i).v-(a i).r-2*j i)≤2^(a i).q
  exact Nat.pow_le_pow_right (by decide) (by omega)

end RangeMode.AG
