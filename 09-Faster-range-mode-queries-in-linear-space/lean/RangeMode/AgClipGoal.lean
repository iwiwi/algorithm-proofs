module

public import RangeMode.AgFillField

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {l : I → Items} {j k s x c : I → Nat}

theorem LocalClip.value (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) (hk : Know e k) (hi : ∀ i, k i<(p i).m) :
    Eval e (fun i => (p i).value (l i) (s i) (j i) (k i)) (fun i => (a i).Z^9) := by
  apply (h.pos v hk hi).afterPair
    ((h.second.hash v h.start (fun _ => (p _).start) hk).raiseZ (by decide))
  intro g hf h₁ h₂
  exact h₁.leIf (hj.pull hf) h₂ (Know.zero _)

theorem LocalClip.goal (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) :
    Eval e (fun i => (p i).goal (l i) (s i) (j i)) (fun i => (a i).Z^11) := by
  have ha : Access e (fun i => (p i).m) (fun i => (p i).value (l i) (s i) (j i))
      (fun i => (a i).Z^9) :=
    ⟨fun hf hk hi => (h.pull hf).value (v.pull hf) (hj.pull hf) hk hi⟩
  exact (ha.maxValue h.room h.m (fun _ => (p _).mp)).mono
    (fun i => LocalStep _ (h.sizeM i))

theorem LocalClip.before (h : LocalClip e a p s) :
    Codec e a (fun i => (p i).box.p) :=
  h.codec h.start (fun _ => Nat.le_of_lt (p _).before)

theorem LocalClip.after (h : LocalClip e a p s) :
    Codec e a (fun i => (p i).box.q) :=
  h.second.send h.start (fun _ => Nat.le_of_lt (p _).before)

theorem LocalClip.member (h : LocalClip e a p s) (hx : Know e x)
    (hc : Know e c) (hi : ∀ i, c i<(p i).box.codes) :
    Test e (fun i => decide (x i ∈ (p i).box.keys (c i))) (fun i => (a i).Z^5) := by
  let q i := (p i).box.q
  let b i := c i%(q i).size
  let d i := c i/(q i).size
  have hb := hc.mod h.after.size
  have hd := hc.div h.after.size
  have hl i : (q i).len (b i)≤(a i).Z :=
    Nat.le_trans (Sift.Format.len_le (Nat.mod_lt _ (q i).sp))
      (Nat.le_trans (h.after.tZ i) (Nat.le_of_eq (Nat.pow_one _)))
  have hu i : d i≤(a i).N :=
    Nat.le_trans (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (q i).sp).mpr (hi i)))
      (Nat.le_trans (h.HZ i) (ZN _))
  refine ((Test.any (t:=fun i => (a i).Z^3)
    (b:=fun i j => decide (d i+(q i).elem (b i) j=x i)) h.room
    (h.after.len hb) ?_).mono (fun i => LocalStep _ (hl i))).congr ?_
  · intro J g f j hf hj hj'
    have he := h.after.pull hf
    have hm := he.elem (hb.pull hf) hj
      (fun i => Nat.lt_of_lt_of_le (hj' i) (Sift.Format.len_le (Nat.mod_lt _ (q _).sp)))
    have hz := ((hd.pull hf).eval _).add hm (he.broad (fun i => by
      have := hu (f i); have := he.elemN i (b (f i)) (j i)
      change d (f i)+(p (f i)).box.q.elem (b (f i)) (j i)≤_
      omega))
    exact hz.letVal (fun hg ht => (Flag.eq (he.room.pull hg) ht (hx.pull (hf.trans hg))).atTime _)
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,Clip.Panel.keys,Sift.Format.read,List.mem_map,b,d,q,Function.comp_def]

end RangeMode.AG
