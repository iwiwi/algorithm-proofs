module

public import RangeMode.AgItemImage

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe
open Sift (Format)

theorem element_limit (p : Format) (c j : Nat) : p.elem c j<3*p.n := by
  have ht := Nat.mul_le_mul_right p.base (Contour.selectVal_bound p.t (c/p.low%p.masks) j)
  have hh : Packed.lane p.base (c%p.low) j<p.base := Nat.mod_lt _ p.hb
  have := Nat.le_mul_of_pos_left p.base p.ht
  rw [Nat.mul_assoc] at ht
  unfold Format.elem Format.n; omega

theorem shape_span {p : Meet.Shape} {i : Nat} (hi : i≤p.depth) :
    p.n i*(p.shape i).n=p.P := by
  change p.n i*(p.t*2^i)=_
  rw [Nat.mul_comm p.t,←Nat.mul_assoc,p.nm hi]

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {b : I → Format} {c j k : I → Nat}

theorem Codec.elemN (h : Codec e a b) (i : I) (x y : Nat) :
    (b i).elem x y<(a i).N := by
  have hu := factorZ (a i) (h.nLimit i)
  exact Nat.lt_of_lt_of_le (element_limit _ _ _)
    (Nat.le_trans (by omega) (powerN _ (k:=11+1) (by decide)))

theorem LocalShape.fields (h : LocalShape e a p) (hj : Know e j)
    (hi : ∀ i, j i≤(p i).depth) (hc : Know e c) :
    Access e (fun i => (p i).a (j i))
      (fun i => ((p i).shape (j i)).elem (c i)) (fun i => (a i).Z^3) :=
  ⟨fun hf hk hu => ((h.codec hj hi).pull hf).elem (hc.pull hf) hk hu⟩

theorem LocalShape.lenZ (h : LocalShape e a p) (i : I) (k : Nat) :
    (p i).a k≤(a i).Z :=
  Nat.le_trans ((p i).slots _) (Nat.le_trans (Nat.le_of_eq (h.teq _)) (a i).tiny)

theorem LocalShape.ix (h : LocalShape e a p) (hj : Know e j)
    (hi : ∀ i, j i≤(p i).depth) (hc : Know e c)
    (hk : Know e k) (hl : ∀ i, k i<(p i).a (j i)) :
    Eval e (fun i => (p i).ix (j i) (c i) (k i)) (fun i => (a i).Z^7) :=
  (h.fields hj hi hc).localAt h.toScalars (h.stats.a hj hi) (fun _ => h.lenZ _ _)
    (fun _ _ _ => (h.codec hj hi).elemN _ _ _) hk hl

theorem LocalShape.fieldRank (h : LocalShape e a p) (hj : Know e j)
    (hi : ∀ i, j i≤(p i).depth) (hc : Know e c)
    (hk : Know e k) (hl : ∀ i, k i<(p i).a (j i)) :
    Eval e (fun i => Dense.rank ((p i).a (j i)) ((p i).field (j i) (c i)) (k i))
      (fun i => (a i).Z^5) :=
  (h.fields hj hi hc).localRank h.toScalars (h.stats.a hj hi) (fun _ => h.lenZ _ _)
    (fun _ _ _ => (h.codec hj hi).elemN _ _ _) hk hl

theorem atRank_lt {d j : Nat} (f : Nat → Int) (hj : j<d) : Dense.atRank d f j<d := by
  rw [←rank_inverse _ hj]
  exact (Directory.champion_spec (Nat.zero_lt_of_lt hj) _).1

end RangeMode.AG
