module

public import RangeMode.AgSeries

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Thin Digits

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {t n x j a : I → Nat} {L : I → List Axis} {P : Nat}

theorem Series.input (h : Series e L t) (ok : ∀ i, Good (L i))
    (hw : Word e (fun i => src (L i))) (hx : Know e x) (hl : ∀ i, x i≤(L i).length) :
    Eval e (fun i => src ((L i).drop (x i))) (fun i => steps (L i).length (t i)) :=
  h.fold hx hl src Axis.src rfl (fun _ _ => rfl)
    (fun i j => (good_sizes (good_drop (ok i) j)).1)
    (fun i j => Nat.lt_of_le_of_lt (src_drop (ok i) j) (hw i))

theorem Series.output (h : Series e L t) (ok : ∀ i, Good (L i))
    (hw : Word e (fun i => dst (L i))) (hx : Know e x) (hl : ∀ i, x i≤(L i).length) :
    Eval e (fun i => dst ((L i).drop (x i))) (fun i => steps (L i).length (t i)) :=
  h.fold hx hl dst Axis.dst rfl (fun _ _ => rfl)
    (fun i j => (good_sizes (good_drop (ok i) j)).2)
    (fun i j => Nat.lt_of_le_of_lt (dst_drop (ok i) j) (hw i))

def turn (ls : List Axis) (t : Nat) := steps (ls.length+1) t

theorem turn_ge (ls : List Axis) (t : Nat) : t ≤ turn ls t :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem turn_steps (ls : List Axis) (t : Nat) : steps ls.length t ≤ turn ls t :=
  steps_le (Nat.le_succ _) (Nat.le_refl _)

structure Axes (e : Env I) (L : I → List Axis) (P : Nat) (t : I → Nat) : Prop where
  list : Series e L t
  good : ∀ i, Good (L i)
  small : ∀ i, Narrow P (L i)
  width : Word e (fun i => src (L i))
  length : Word e (fun i => (L i).length)

theorem Axes.pull (h : Axes e L P t) (hf : Refines e g f) :
    Axes g (fun i => L (f i)) P (fun i => t (f i)) :=
  ⟨h.list.pull hf,fun _ => h.good _,fun _ => h.small _,h.width.pull hf,h.length.pull hf⟩

theorem Axes.size (h : Axes e L P t) :
    Eval e (fun i => src (L i)) (fun i => turn (L i) (t i)) :=
  ((h.list.input h.good h.width (Know.zero e) (fun _ => Nat.zero_le _)).mono
    (fun _ => turn_steps ..)).congr (fun _ => by rw [List.drop_zero])

theorem Axes.tail (h : Axes e L P t) (hx : Know e x) (hl : ∀ i, x i≤(L i).length) :
    Eval e (fun i => dst ((L i).drop (x i))) (fun i => turn (L i) (t i)) :=
  (h.list.output h.good (h.width.le (fun i => narrow_out (h.small i))) hx hl).mono
    (fun _ => turn_steps ..)

theorem Axes.extent (h : Axes e L P t) (hx : Know e x) (hl : ∀ i, x i≤(L i).length) :
    Eval e (fun i => span (L i) (x i)) (fun i => turn (L i) (t i)) := by
  have ht := (h.list.input h.good h.width hx hl).mono
    (s:=fun i => turn (L i) (t i)) (fun _ => turn_steps ..)
  have u : Eval e (fun i => src ((L i).take (x i))) (fun i => turn (L i) (t i)) := by
    apply (h.size.div ht).congr
    intro i
    exact (congrArg (fun b => b/src ((L i).drop (x i))) (src_split (L i) (x i)).symm).trans
      (Nat.mul_div_cancel _ (good_sizes (good_drop (h.good i) _)).1)
  exact u.mul (h.tail hx hl) (h.width.le (fun i => span_bound (h.small i) _))

theorem src_axis {ls : List Axis} {k : Nat} (h : Good ls) (hk : k<ls.length) :
    (axis ls k).src ≤ src ls := by
  have hd := src_drop h k
  rw [axis_drop hk,src] at hd
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (good_sizes (good_drop h _)).1) hd

structure Pivot (e : Env I) (L : I → List Axis) (P : Nat) (t x : I → Nat) : Prop extends
    Axes e L P t where
  idx : Know e x
  lt : ∀ i, x i<(L i).length

theorem Pivot.pull (h : Pivot e L P t x) (hf : Refines e g f) :
    Pivot g (fun i => L (f i)) P (fun i => t (f i)) (fun i => x (f i)) :=
  ⟨h.toAxes.pull hf,h.idx.pull hf,fun _ => h.lt _⟩

theorem Pivot.op (h : Pivot e L P t x) :
    Switch e (fun i => axis (L i) (x i)) (fun i => turn (L i) (t i)) :=
  (h.list.axisAt h.idx h.lt).mono (fun _ => turn_ge ..)

theorem Pivot.len (h : Pivot e L P t x) :
    Eval e (fun i => (axis (L i) (x i)).src) (fun i => turn (L i) (t i)) :=
  (h.op.map Axis.src).nat (h.width.le (fun i => src_axis (h.good i) (h.lt i)))

theorem Pivot.now (h : Pivot e L P t x) :
    Eval e (fun i => dst ((L i).drop (x i))) (fun i => turn (L i) (t i)) :=
  h.tail h.idx (fun i => Nat.le_of_lt (h.lt i))

theorem Pivot.later (h : Pivot e L P t x) :
    Eval e (fun i => dst ((L i).drop (x i+1))) (fun i => turn (L i) (t i)) :=
  h.tail (h.idx.add h.list.room.one (h.length.le h.lt)) h.lt

end RangeMode.AG
