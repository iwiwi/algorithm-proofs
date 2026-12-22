module

public import RangeMode.AgShapeFields

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {c j k b s : I → Nat}

theorem LocalShape.start (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth)
    (hb : Know e b) (hu : ∀ i, b i<(p i).n (j i)) :
    Know e (fun i => b i*((p i).shape (j i)).n) := by
  apply hb.mul (h.codec hj hi).n
  apply h.nat
  intro i
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (hu i)))
  rw [shape_span (hi i)]
  exact Nat.le_trans (h.sizeP _) (ZN _)

theorem LocalShape.slot (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth)
    (hb : Know e b) (hu : ∀ i, b i<(p i).n (j i)) (hc : Know e c)
    (hk : Know e k) (hl : ∀ i, k i<(p i).a (j i)) :
    Eval e (fun i => (p i).atSlot (j i) (b i) (c i) ((p i).ix (j i) (c i) (k i)))
      (fun i => (a i).Z^7) := by
  apply (h.ix hj hi hc hk hl).letVal
  intro g hf hv
  have hz := h.codec hj hi
  have he := (hz.pull hf).elem (hc.pull hf) hv (fun _ => atRank_lt _ (hl _))
  apply (((h.start hj hi hb hu).pull hf).eval _).add (he.raiseZ (by decide))
  apply (h.toScalars.pull hf).broad
  intro i; simp only [id]
  have hs := Nat.mul_le_mul_right ((p i).shape (j i)).n (Nat.le_of_lt (hu i))
  rw [shape_span (hi i)] at hs
  have hm := Nat.le_trans (h.sizeP i) (ZN _)
  have hh := hz.elemN i (c i) ((p i).ix (j i) (c i) (k i))
  omega

theorem Seeded.offset (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r)
    (hb : Know e b) (hu : ∀ i, b i<(p i).n (j i)) (hc : Know e c)
    (hk : Know e k) (hl : ∀ i, k i<(p i).a (j i)) :
    Eval e (fun i => (p i).offset (s i) (l i).token (j i) (b i) (c i) (k i))
      (fun i => (a i).Z^11) := by
  have hd i : j i≤(p i).depth := Nat.le_succ_of_le (hi i)
  have hm := h.image u hj hi (h.start hj hd hb hu)
  apply ((h.slot hj hd hb hu hc hk hl).raiseZ (by decide : 7≤11)).letVal
  intro g hf hv
  have hp := h.pull hf
  apply ((hp.image (u.pull hf) (hj.pull hf) hi hv).sub (hm.pull hf)).add ((hk.pull hf).eval _)
  have hs := h.send hj hd
  exact hp.nat (fun i => Nat.le_trans
    (Nat.le_of_lt (Meet.Shape.offset_bound (s i) (l i).token (b i) (c i) (hl i))) (hs.small i))

end RangeMode.AG
