module

public import RangeMode.AgBuildTree

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Thin

def layerWord (w : Nat) (L : List Axis) (v : Mem) (r j : Nat) :=
  residue w (level L v (L.length-r) j)

def layerTape (w : Nat) (L : List Axis) (v : Mem) (r : Nat) : Mem :=
  fun j => (layerWord w L v r j : Int)

variable {I : Type} {e : Env I} {v : I → Mem} {t k r : I → Nat} {P : Nat}
  {L : I → List Axis}

theorem Axes.advance (h : Axes e L P t) (hr : Know e r)
    (hl : ∀ i, r i<(L i).length)
    (hb : Cached e (fun i => src (L i))
      (fun i => layerTape (e.a i).w (L i) (v i) (r i))) :
    Writes e (fun i => src (L i)) (fun i => layerTape (e.a i).w (L i) (v i) (r i+1))
      (fun i => steps (src (L i)) (turn (L i) (t i))) (fun _ => 0) := by
  let x := fun i => (L i).length-(r i+1)
  have hx : Know e x := h.list.length.sub (hr.add h.list.room.one (h.length.le hl))
  have hp : Pivot e L P t x := ⟨h,hx,fun i =>
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hl i)) (Nat.succ_pos _)⟩
  have hv : Values e (fun i => src (L i)) (fun i => level (L i) (v i) (x i+1))
      (fun i => turn (L i) (t i)) := by
    constructor
    intro J g f j hf hj hjl
    have hz := (hb.pull hf).at (r:=fun i =>
      layerWord (e.a (f i)).w (L (f i)) (v (f i)) (r (f i))) hj hjl
    apply Eval.congr (hz.eval _)
    intro i
    simp only [layerWord,hf.same,show x (f i)+1=(L (f i)).length-r (f i) by
      have := hl (f i); unfold x; omega]
  apply Writes.nat (r:=fun i => layerWord (e.a i).w (L i) (v i) (r i+1)) hb.length
  constructor
  intro J g f j hf hj _
  apply Eval.congr ((hp.pull hf).evaluate hj (hv.pull hf) (fun _ => Nat.le_refl _))
  intro i; rw [hf.same]; rfl

theorem layer_cost (m n t : Nat) (hp : 0<n) :
    steps n t + (m + Probe.total m (fun _ => steps n t + (n+n))) + 1 ≤
      4*((m+1)*steps n t + 1) := by
  rw [Probe.total_const,Nat.mul_add,Nat.mul_add,Nat.succ_mul m]
  have hu := Nat.mul_le_mul_left m (steps_ge n t)
  have hv : m≤m*n := Nat.le_mul_of_pos_right _ hp
  omega

def layerWork (L : List Axis) (t : Nat) := (L.length+1)*steps (src L) (turn L t)

theorem Axes.layers (h : Axes e L P t) (hn : Know e (fun i => src (L i)))
    (hv : Values e (fun i => src (L i)) v (fun i => turn (L i) (t i))) :
    Writes e (fun i => src (L i))
      (fun i => layerTape (e.a i).w (L i) (v i) (L i).length)
      (fun i => layerWork (L i) (t i)) (fun i => 2*src (L i)+1) := by
  have hz : Access e (fun i => src (L i)) (fun i => layerWord (e.a i).w (L i) (v i) 0)
      (fun i => turn (L i) (t i)) := by
    constructor
    intro J g f j hf hj _
    apply Eval.congr ((h.pull hf).pad hj (hv.pull hf))
    intro i; rw [hf.same]; rfl
  apply Writes.atTime _ 4 (fun i => layer_cost (L i).length _ (turn (L i) (t i))
    (good_sizes (h.good i)).1)
  apply Writes.iterate (r:=fun i => layerTape (e.a i).w (L i) (v i))
    (τ:=fun i _ => steps (src (L i)) (turn (L i) (t i))) (b:=fun _ => 0)
    h.list.length (Writes.nat hn hz) (fun _ => Nat.le_refl _)
  intro J g f j hf hj hi hc
  have hb : Cached g (fun i => src (L (f i)))
      (fun i => layerTape (g.a i).w (L (f i)) (v (f i)) (j i)) := by
    simp only [hf.same]; exact hc
  apply ((h.pull hf).advance hj hi hb).congr
  intro i _ _; rw [hf.same]

end RangeMode.AG
