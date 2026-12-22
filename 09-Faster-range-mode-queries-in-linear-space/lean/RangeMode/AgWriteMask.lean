module

public import RangeMode.AgStoreAxes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Packet Tensor

theorem mask_raw (b : Base) (k : Nat) : b.raw^k≤maskWork b k :=
  Nat.le_trans (steps_ge ..) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem mask_emit_cost (b : Base) (k s : Nat) :
    steps (b.stride k s) k≤maskWork b k :=
  Nat.le_trans (steps_le (Nat.div_le_self _ _)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem mask_src {j k : Nat} (b : Base) (h : j<2^k) : src (stored b k j)=b.raw^k := by
  rw [stored,Base.storage_src,mask_length h]

theorem mask_len_eq {j k : Nat} (b : Base) (h : j<2^k) : (stored b k j).length=k := by
  simp [stored,Base.storage,mask_length h]

variable {I : Type} {e : Env I} {b : Base} {k s j x w : I → Nat} {u : I → List Nat}
  {v : I → Mem}

theorem Mask.readLayer (h : Mask e b u k s j)
    (hc : Cached e (fun i => src (stored b (k i) (j i))) (fun i =>
      layerTape (w i) (stored b (k i) (j i)) (v i) (stored b (k i) (j i)).length))
    (hw : ∀ i, w i=(e.a i).w) (hx : Know e x) (hl : ∀ i, x i<b.stride (k i) (s i)) :
    RingEval e (fun i => b.write (s i) (v i) (maskAt (k i) (j i)) (x i)) k := by
  have ht := hc.at (r:=fun i =>
    layerWord (w i) (stored b (k i) (j i)) (v i) (stored b (k i) (j i)).length)
    hx (fun i => by rw [mask_src b (h.lt i)]
                    exact Nat.lt_of_lt_of_le (hl i) (Nat.div_le_self ..))
  have hn : RingKnow e (fun i => level (stored b (k i) (j i)) (v i) 0 (x i)) :=
    ht.congr (fun i => by simp only [layerWord,hw,Nat.sub_self])
  have ha := (h.test.map (fun c => if c then (1:Int) else 0)).int
  apply (ha.mul (hn.eval k)).congr
  intro i; rw [stored_level]; split <;> simp [stored]

theorem Mask.layerInput (h : Mask e b u k s j)
    (hv : Values e (fun i => b.raw^k i) v (fun i => steps (k i) (k i))) :
    Values e (fun i => src (stored b (k i) (j i))) v
      (fun i => turn (stored b (k i) (j i)) (k i)) := by
  constructor
  intro J g f x hf hx hl
  apply (hv.get hf hx _).mono
  · intro i; dsimp only; rw [turn,mask_len_eq b (h.lt _)]
    exact steps_le (Nat.le_succ _) (Nat.le_refl _)
  intro i; rw [←mask_src b (h.lt (f i))]; exact hl i

theorem Mask.turn_le (h : Mask e b u k s j) (i : I) :
    turn (stored b (k i) (j i)) (k i) ≤ maskWork b (k i) := by
  rw [turn,mask_len_eq b (h.lt i)]
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos b.raw_pos)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem Mask.write (h : Mask e b u k s j)
    (hv : Values e (fun i => b.raw^k i) v (fun i => steps (k i) (k i)))
    (hw : ∀ i, ∀ z<b.stride (k i) (s i),
      2*(b.write (s i) (v i) (maskAt (k i) (j i)) z).natAbs<2^(e.a i).w) :
    Writes e (fun i => b.stride (k i) (s i))
      (fun i => b.write (s i) (v i) (maskAt (k i) (j i)))
      (fun i => maskWork b (k i)) (fun i => 4*b.raw^k i+1) := by
  apply Writes.pin (h.axes.size.mono h.turn_le)
  intro J g f hf hn
  have hp := (h.axes.pull hf).layers hn ((h.layerInput hv).pull hf)
  have ht := hp.mono (fun i => Nat.le_of_eq (maskWork_eq b (mask_length (h.lt (f i)))))
  apply ht.usingTable (b:=fun _ => 0)
    (fun i => by rw [mask_src b (h.lt (f i))]; omega)
    (fun i => by rw [mask_src b (h.lt (f i))]; omega)
    (fun i => by rw [mask_src b (h.lt (f i))]; exact mask_raw ..)
    (fun _ => Nat.le_trans (Nat.div_le_self ..) (mask_raw ..))
  intro K d m hm hc
  have he := hf.trans hm
  apply Writes.mono (Writes.batch (t:=fun i => k (f (m i))) (h.stride.pull he) _)
    (fun _ => mask_emit_cost ..)
  intro S l n z hu hz hl
  have hr := he.trans hu
  apply ((h.pull hr).readLayer (hc.pull hu)
    (fun i => ((hm.trans hu).same i ▸ rfl)) hz hl).signed (h.path.room.pull hr)
  intro i; rw [hr.same]; exact hw _ _ (hl _)

end RangeMode.AG
