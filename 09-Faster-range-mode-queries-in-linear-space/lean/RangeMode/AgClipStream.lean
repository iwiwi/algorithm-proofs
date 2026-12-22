module

public import RangeMode.AgClipRank

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
variable {I : Type} {e : Env I} {p : I → Clip.Tile} {j : I → Nat} {m v b a c : I → Mem}
  {A : ∀ i, (p i).box.Map} {S : I → Deep.Mask}

theorem ClipStats.row (h : ClipStats e p) (hm : Reader e m) (hv : Reader e v)
    (hb : Reader e b) (hj : Know e j) (hi : ∀ i, j i<(p i).box.n)
    (ha : ∀ i, (p i).box.Ready (A i) (S i) (m i) (v i) (b i)) :
    let y := fun i => (p i).box.row (m i) (v i) (b i) (j i)
    Emit e (fun i => (y i).val) (fun i => (y i).time) := by
  have hh := hj.add h.room.one (h.shape.little (fun i =>
    Nat.le_trans (hi i) ((p i).num _)))
  have hx := h.idOf hm hv hb hj (fun i => Nat.le_of_lt (hi i)) ha
  have hy := h.idOf hm hv hb hh hi ha
  have ht := hy.add h.room.one ((h.count S).le (fun i => (ha i).limit (hi i)))
  have hk := ht.sub hx
  apply Emit.mono (h.loop (hm.move (h.n.capSum h.room.one h.room)) hv hj hx hk ?_)
  · exact fun _ => Nat.le_add_left _ _
  apply (h.count S).le
  intro i
  have he := (ha i).incr _ (hi i)
  rw [Nat.add_sub_of_le (Nat.le_succ_of_le he)]
  exact (ha i).limit (hi i)

theorem ClipStats.stream (h : ClipStats e p) (hm : Reader e m) (hv : Reader e v)
    (hb : Reader e b) (ha : ∀ i, (p i).box.Ready (A i) (S i) (m i) (v i) (b i)) :
    let y := fun i => (p i).box.stream (m i) (v i) (b i)
    Emit e (fun i => bundle (p i).box.n (y i).val) (fun i => (y i).time) := by
  let s := fun i j => ((p i).box.row (m i) (v i) (b i) j).time
  apply Emit.atTime (Emit.independent (s:=s) h.n ?_) 2
  · intro i
    have hh : total (p i).box.n (fun _ => 1) ≤ total (p i).box.n (s i) := by
      apply total_le
      intro j _
      dsimp only [s,Clip.Panel.row]; omega
    rw [total_const,Nat.mul_one] at hh
    change _ ≤ 2*(64+total (p i).box.n (s i)+1)
    omega
  intro J g f j hf hj hi
  exact (h.pull hf).row (A:=fun i => A (f i)) (S:=fun i => S (f i))
    (hm.pull hf) (hv.pull hf) (hb.pull hf) hj hi (fun _ => ha _)

theorem ClipStats.steps (h : ClipStats e p) : Know e (fun i => (p i).steps) :=
  h.shape.depth.sub h.d

theorem ClipStats.shift (h : ClipStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).steps) :
    Know e (fun i => (p i).d+j i) :=
  h.d.add hj (h.shape.depthFit.le (fun i => Nat.le_succ_of_le (Clip.Tile.valid (hi i))))

theorem ClipStats.sifter (h : ClipStats e p) (ha : Reader e a) (hc : Reader e c)
    (hl : Know e (fun i => (p i).layers)) :
    Sifter e (fun i => (p i).late) (fun i => (p i).cables (a i) (c i)) := by
  have hz := h.shift h.steps (fun _ => Nat.le_refl _)
  have he := fun i => Nat.le_of_eq (p i).plus
  refine ⟨h.room,h.steps,h.shape.depthFit.le (fun i =>
    Nat.succ_le_succ (Nat.sub_le ..)),ha.view hl,h.shape.a hz he,h.shape.width hz he,
    h.shape.little (fun i => (p i).sizeP),?_,?_⟩
  · intro J g f j hf hj hi
    have hu := h.pull hf
    exact ⟨hu.shape.n (hu.shift hj hi),hu.shape.little (fun _ => Meet.Shape.num _ _)⟩
  intro J g f j hf hj hi
  have hu := h.pull hf
  exact hu.shape.link (ha.pull hf) (hc.pull hf) (hu.shift hj (fun i => Nat.le_of_lt (hi i)))
    (fun i => Clip.Tile.earlier (hi i))

end RangeMode.AG
