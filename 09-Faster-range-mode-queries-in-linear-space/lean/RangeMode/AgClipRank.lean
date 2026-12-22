module

public import RangeMode.AgClipStats

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Deep

theorem panel_rank {z : Clip.Panel} {a : z.Map} {S : Deep.Mask} {m v b : Mem}
    (h : z.Ready a S m v b) {i : Nat} (hi : i≤z.n) :
    z.readRank v b (m i).toNat ≤ z.H := by
  have hx : (m i).toNat<z.H := by
    rw [left_part h.data i (Nat.lt_succ_of_le hi),Int.toNat_natCast]
    exact a.bound _
  have hy : (m i).toNat/z.t < z.pages :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hx))
  have hz : z.readRank v b (m i).toNat = Deep.weight (m i).toNat S := by
    rw [Clip.Panel.readRank,left_part h.tape _ hy,left_part (right_part h.tape) _ hy,
      Int.toNat_natCast,Int.toNat_natCast,Clip.Panel.raw,
      Clip.Panel.compressed h.count (Nat.mod_lt _ z.tp)]
    unfold Deep.weight
    rw [← Mix.total_plus,Nat.div_add_mod']
  rw [hz]
  exact Nat.le_trans (Subset.weight_bound ..) (Nat.le_of_lt hx)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Clip.Tile} {j x y k : I → Nat} {m v b : I → Mem}
  {A : ∀ i, (p i).box.Map} {S : I → Deep.Mask}

theorem ClipStats.rank (h : ClipStats e p) (hm : Reader e m) (hv : Reader e v)
    (hb : Reader e b) (hj : Know e j) (hi : ∀ i, j i≤(p i).box.n)
    (ha : ∀ i, (p i).box.Ready (A i) (S i) (m i) (v i) (b i)) :
    Know e (fun i => (p i).box.readRank (v i) (b i) (m i (j i)).toNat) := by
  have hx := hm.nat hj
  have hy := hx.div h.t
  have hz := Reader.pop h.t hb ((hv.move h.pages).nat hy) (hx.mod h.t) h.room
  exact (hv.nat hy).add hz (h.shape.little (fun i =>
    Nat.le_trans (panel_rank (ha i) (hi i)) (p i).smallH))

theorem ClipStats.idOf (h : ClipStats e p) (hm : Reader e m) (hv : Reader e v)
    (hb : Reader e b) (hj : Know e j) (hi : ∀ i, j i≤(p i).box.n)
    (ha : ∀ i, (p i).box.Ready (A i) (S i) (m i) (v i) (b i)) :
    Know e (fun i => (p i).box.idOf (m i) (v i) (b i) (j i)) :=
  ((hm.nat hj).div h.width).add ((h.rank hm hv hb hj hi ha).div h.a)
    ((h.count S).le (fun i => Nat.le_of_lt ((ha i).limit (hi i))))

theorem ClipStats.fetch (h : ClipStats e p) (hv : Reader e v) (hj : Know e j) :
    Know e (fun i => (p i).box.fetch (v i) (j i)) :=
  ((hv.move h.pages).move h.pages).nat hj

theorem ClipStats.lookup (h : ClipStats e p) (hm : Reader e m)
    (hj : Know e j) (hx : Know e x) (hy : Know e y) :
    Carry e (fun i => (p i).box.lookup (m i) (j i) (x i) (y i)) :=
  (((hm.move (hj.addr.mul h.line h.room)).move (hx.addr.mul h.part h.room)).move
    (hy.addr.mul h.one h.room)).carry h.room

theorem ClipStats.loop (h : ClipStats e p) (hm : Reader e m) (hv : Reader e v)
    (hj : Know e j) (hx : Know e x) (hk : Know e k)
    (hw : Word e (fun i => x i+k i)) :
    let a := fun i => Sift.Acc.blank (p i).box.p
    let r := fun i => (p i).box.loop (m i) (v i) (j i) (x i) (k i) (a i)
    Emit e (fun i => (r i).val.finish) (fun i => (r i).time) := by
  let a := fun i => Sift.Acc.blank (p i).box.p
  let z := fun i => clipRule (p i).box (m i) (v i) (j i) (x i)
  have hr : Rules e k z := by
    refine ⟨?_⟩
    intro J g f u y hf hu hi hy
    have hh := h.pull hf
    have hs := (hx.pull hf).add hu ((hw.pull hf).le
      (fun i => Nat.add_le_add_left (Nat.le_of_lt (hi i)) _))
    exact hh.lookup (hm.pull hf) (hj.pull hf) hy (hh.fetch (hv.pull hf) hs)
  have ht := (hr.use hk a).after (blank_emit h.room (h.shape.blank h.d
    (fun i => Nat.le_of_lt (p i).before)))
  simp only [z,roll_clip] at ht
  apply ht.mono
  intro i
  have hh := (p i).box.loop_time (m i) (v i) (j i) (x i) (k i) (a i)
  dsimp only [a,Sift.Acc.blank,List.length_nil] at hh ⊢
  omega

end RangeMode.AG
