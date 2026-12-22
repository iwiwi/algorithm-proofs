module

public import RangeMode.AgWritePacket

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Bulk Packet Thin

def rawSlots (H : Index) := H.L.raw^H.k

def indexSetup (H : Index) (q : Nat) := q*(H.C*packetSetup H.L H.k)

theorem packetSetup_pos (b : Base) (k : Nat) : 0<packetSetup b k :=
  Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.lt_of_lt_of_le (Nat.pow_pos b.raw_pos) (mask_raw ..))

variable {I : Type} {e : Env I} {a : I → Band.Params} {H : I → Index}
  {q : I → Nat} {v : I → Mem} {X : I → Matrix}

theorem IndexData.chunk (h : IndexData e H q)
    (hv : Values e (fun i => rawSlots (H i)) v (fun i => steps (H i).k (H i).k))
    (hw : ∀ i, ∀ z<(H i).unitWords,
      2*((H i).L.build (H i).k (H i).s (v i) z).natAbs<2^(e.a i).w) :
    Writes e (fun i => (H i).unitWords) (fun i => (H i).L.build (H i).k (H i).s (v i))
      (fun i => packetSetup (H i).L (H i).k) (fun i => 4*rawSlots (H i)+1) := by
  obtain ⟨b,hb,hs⟩ := h.packet (Know.zero _)
  simp only [Index.unitWords,rawSlots,hb] at hw hv ⊢
  exact hs.write hv hw

theorem IndexData.generate (h : IndexData e H q) (hq : Know e q)
    (hx : Entries e (fun i => q i*(H i).t.R^(H i).k) (fun i => (H i).lanes*(H i).t.D^(H i).k) X)
    (hw : ∀ i, ∀ z<(H i).space (q i), 2*((H i).build (X i) z).natAbs<2^(e.a i).w) :
    Writes e (fun i => (H i).space (q i)) (fun i => (H i).build (X i))
      (fun i => indexSetup (H i) (q i)) (fun i => 4*rawSlots (H i)+1) := by
  apply Writes.times (w:=fun i => (H i).rowImage (X i))
    (t:=fun i => (H i).C*packetSetup (H i).L (H i).k)
    hq (fun i => Nat.mul_pos (H i).hc (packetSetup_pos ..))
  intro J g f r hf hr hi
  apply Writes.times (w:=fun i j => (H (f i)).L.build (H (f i)).k (H (f i)).s
    ((H (f i)).stripe (X (f i)) (r i) j))
    (t:=fun i => packetSetup (H (f i)).L (H (f i)).k)
    (h.C.pull hf) (fun _ => packetSetup_pos ..)
  intro K l m j hm hj hl
  have hu := hf.trans hm
  have hh := h.pull hu
  apply hh.chunk (hh.stripe (hx.pull hu) (hr.pull hm) (fun _ => hi _) hj hl)
  intro i z hz
  have hz' : z<(H (f (m i))).unitWords := hz
  have hy : Digits.pair (H (f (m i))).unitWords (j i) z<(H (f (m i))).rowWords := Digits.pair_lt (hl i) hz'
  have hv := hw _ _ (Digits.pair_lt (hi (m i)) hy)
  rw [Index.build,pack,Digits.pair_fst hy,Digits.pair_snd hy,Index.rowImage,pack,
    Digits.pair_fst hz',Digits.pair_snd hz'] at hv
  rw [hu.same]
  exact hv

end RangeMode.AG
