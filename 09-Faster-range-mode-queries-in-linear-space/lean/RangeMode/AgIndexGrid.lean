module

public import RangeMode.AgIndices

@[expose] public section

namespace RangeMode.AG
open Thin Bulk Packet

variable {I : Type} {e : Env I} {H : I → Index} {q c r j d l : I → Nat}
  {m : I → Mem} {X : I → Matrix}

abbrev Source (e : Env I) (H : I → Index) (q : I → Nat) (X : I → Matrix) :=
  Entries e (fun i => q i*(H i).t.R^(H i).k) (fun i => (H i).lanes*(H i).t.D^(H i).k) X

theorem IndexData.draw (h : IndexData (e.showing l) H q)
    (hx : Source (e.showing l) H q X) (hm : Reader (e.showing l) m)
    (hc : Know (e.showing l) c) (hr : Know (e.showing l) r) (hi : ∀ i, r i<q i)
    (hj : Know (e.showing l) j) (hb : ∀ i, j i<(H i).C)
    (u : Region e l d (fun i => packetWords (H i).L (H i).k (H i).s)) :
    Act e (fill e d (fun i => packetWords (H i).L (H i).k (H i).s)
      (fun i => stripeTape (e.a i).w (H i) (c i) (r i) (X i) (m i) (j i)))
      (fun i => packetTime (H i).L (H i).k (H i).s (steps (H i).k (H i).k)) := by
  obtain ⟨b,he,hs⟩ := h.packet hc
  have hv := h.stripe hx hr hi hj hb
  have hw := h.packetWord
  simp only [stripeTape,he] at hv hw u ⊢
  exact hs.build hv (h.stored hr hj hm) hw u

theorem IndexData.build (h : IndexData (e.showing l) H q)
    (hx : Source (e.showing l) H q X) (hm : Reader (e.showing l) m)
    (hc : Know (e.showing l) c) (hr : Know (e.showing l) r) (hi : ∀ i, r i<q i)
    (u : Region e l d (fun i => indexWords (H i))) :
    Act e (fill e d (fun i => indexWords (H i))
      (fun i => indexTape (e.a i).w (H i) (c i) (r i) (X i) (m i)))
      (fun i => indexTime (H i)) := by
  apply u.grid (v:=fun i => stripeTape (e.a i).w (H i) (c i) (r i) (X i) (m i))
    (t:=fun i => packetTime (H i).L (H i).k (H i).s (steps (H i).k (H i).k))
    h.C h.packetWidth (fun _ => packet_pos ..)
  intro J g f j hf hj hb _ w
  apply ((h.pull hf).draw (hx.pull hf) (hm.pull hf) (hc.pull hf) (hr.pull hf)
    (fun _ => hi _) hj hb w).equal
  intro i; unfold fill; dsimp only [Function.comp_apply]
  rw [show g.a i=e.a (f i) from hf.same i]

theorem IndexData.access (h : IndexData e H q) (hc : Know e c)
    (v : Buffer e d (fun i => packetWords (H i).L (H i).k (H i).s)
      (fun i => stripeTape (e.a i).w (H i) (c i) (r i) (X i) (m i) (j i))) (a : I → Nat) :
    Values e (fun i => (H i).width)
      (fun i => ((H i).part (a i) (c i) (X i) (view (m i) (r i*(H i).rowWords))
        (r i) (j i)).val) (fun i => 2^(H i).k) := by
  obtain ⟨b,he,hs⟩ := h.packet hc
  have hw := h.packetWord
  simp only [stripeTape,Index.part,Index.width,he] at hw v ⊢
  exact hs.read hw v (fun i => (H i).cost (a i))

theorem IndexData.read (h : IndexData e H q) (hc : Know e c)
    (v : Buffer e d (fun i => indexWords (H i))
      (fun i => indexTape (e.a i).w (H i) (c i) (r i) (X i) (m i))) (a : I → Nat) :
    Values e (fun i => (H i).lanes)
      (fun i => ((H i).query (a i) (c i) (X i) (m i) (r i)).val) (fun i => 2^(H i).k) := by
  constructor
  intro J g f y hf hy hl
  have hv := (h.width.pull hf)
  let j := fun i => y i/(H (f i)).width
  have hb := Buffer.part (n:=fun i => (H (f i)).C)
    (v:=fun i => stripeTape (e.a (f i)).w (H (f i)) (c (f i)) (r (f i)) (X (f i)) (m (f i)))
    (v.pull hf) (hy.div hv) (h.packetWidth.pull hf)
    (fun i => (Nat.div_lt_iff_lt_mul (H (f i)).width_pos).mpr (hl i)) (fun _ => packet_pos ..)
  have hw := (h.pull hf).access (j:=j) (m:=fun i => m (f i)) (X:=fun i => X (f i))
    (r:=fun i => r (f i)) (hc.pull hf) (hb.congr (fun i => by rw [hf.same]))
    (fun i => a (f i))
  exact hw.get (Refines.refl g) (hy.mod hv) (fun i => Nat.mod_lt _ (H (f i)).width_pos)

end RangeMode.AG
