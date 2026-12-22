module

public import RangeMode.AgCellBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Digits

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {c j k b s : I → Nat}

theorem Seeded.seq (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r)
    (hb : Know e b) (hu : ∀ i, b i<(p i).n (j i)) (hc : Know e c) :
    let f := fun i => (p i).seq (s i) (l i).token (j i) (b i) (c i)
    Access e (fun i => (f i).length) (fun i => nth (f i)) (fun i => (a i).Z^11) := by
  constructor
  intro J g f k hf hk hl
  simp only [Meet.Shape.seq_len] at hl
  apply ((h.pull hf).offset (u.pull hf) (hj.pull hf) (fun _ => hi _)
    (hb.pull hf) (fun _ => hu _) (hc.pull hf) hk hl).congr
  exact fun i => (nth_map_range (hl i) _).symm

theorem Seeded.request (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r)
    (hb : Know e b) (hu : ∀ i, b i<(p i).n (j i)) (hc : Know e c) :
    Writes e (fun _ => 1)
      (fun i _ => ((p i).request (s i) (l i).token (j i) (b i) (c i) : Int))
      (fun i => (a i).Z^13) (fun i => 8*(a i).Z) := by
  have hd i : j i≤(p i).depth := Nat.le_succ_of_le (hi i)
  have hs := h.send hj hd
  let v := fun i => (p i).seq (s i) (l i).token (j i) (b i) (c i)
  have hv i : (v i).length=((p i).send (j i)).a := Meet.Shape.seq_len ..
  have hz i : (v i).length≤(a i).Z := Nat.le_trans (Nat.le_of_eq (hv i)) (h.lenZ _ _)
  refine cacheList (xs:=v) (b:=fun _ => 0) (hs.slots.congr (fun _ => (hv _).symm))
    (h.seq u hj hi hb hu hc) (fun i => LocalStep _ (hz i))
    (fun _ => Zpower_pos ..) (fun i => by dsimp; have := hz i; have := (a i).zp; omega) ?_
  intro J g f hf hm
  have ha := h.pull hf
  have hx := (h.image u hj hi (h.start hj hd hb hu)).pull hf
  have hy := (hs.pull hf).encoding hm (fun _ => Nat.le_of_eq (hv _))
  apply Writes.single ha.room
  apply (hx.raiseZ (by decide : 11≤13)).pair (hy.raiseZ (by decide)) ((hs.size.pull hf).eval _)
  apply ha.nat
  intro i
  have hl := Meet.Shape.image_lt (s (f i)) (l (f i)).token (hi (f i))
    (b (f i)*((p (f i)).shape (j (f i))).n)
  apply Nat.le_trans (Nat.le_of_lt (pair_lt hl (Sift.Format.code_lt (Nat.le_of_eq (hv (f i))))))
  apply Nat.le_trans (Meet.Shape.sent (hd _))
  rw [h.zeq]; exact powerN _ (by decide)

end RangeMode.AG
