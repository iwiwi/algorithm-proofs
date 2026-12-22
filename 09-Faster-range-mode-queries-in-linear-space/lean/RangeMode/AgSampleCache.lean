module

public import RangeMode.AgTileSamples

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Digits

def sampleRows (a : Band.Params) := order a*tileSpan a
def sampleSpace (a : Band.Params) := sampleRows a*a.Q
def sampleWord (a : Band.Params) (T : Tile) (X : Matrix) (k u r : Nat) :=
  residue (bits a) (sample a T X k (u/tileSpan a) (u%tileSpan a) r)
def tileSamples (a : Band.Params) (T : Tile) (X : Matrix) (k : Nat) :=
  pack a.Q (fun u r => (sampleWord a T X k u r : Int))

theorem rows_small (a : Band.Params) : sampleRows a≤a.N^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans (order_Z _) (ZN _)) (tileSpan_small _)

theorem sample_time (a : Band.Params) :
    sampleRows a*steps a.Q (sampleTime a) ≤ thinWork a := by
  have ht : sampleTime a+1≤tileSpan a*a.Z^6 := by
    rw [sampleTime,Nat.pow_succ a.Z 5,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_add_of_pos_right
      (Nat.mul_pos (tileSpan_pos a) (Nat.pow_pos (n:=5) a.zp))))
      (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (twoZ _))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (order_Z a)) (Nat.mul_le_mul_left _ ht))
  apply Nat.le_trans _ (thin_tileSpan a (by decide : 7≤500))
  rw [Nat.pow_succ a.Z 6]; exact Nat.le_of_eq (by ac_rfl)

theorem sample_space (a : Band.Params) : sampleSpace a≤thinWork a :=
  Nat.le_trans (Nat.mul_le_mul_left _ (steps_ge ..)) (sample_time _)

variable {I : Type} {e : Env I} {a : I → Band.Params} {T : Tile}
  {p j r k s : I → Nat} {X : I → Matrix}

theorem Timing.tileSpan (h : Timing e a) : Know e (fun i => AG.tileSpan (a i)) :=
  (h.times dim h.depth (h.logWord (fun _ =>
    Nat.le_trans (h_depth _) (inner_small _)))).pow (h.nat (fun _ => tileSpan_small _))

theorem Timing.sampleRows (h : Timing e a) : Know e (fun i => AG.sampleRows (a i)) :=
  h.order.mul h.tileSpan (h.square (fun _ => rows_small _))

theorem Timing.cacheTile (h : Timing e a) (ht : ∀ i, Suitable (a i) T)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X) (hk : Know e k) :
    Writes e (fun i => sampleSpace (a i)) (fun i => tileSamples (a i) T (X i) (k i))
      (fun i => thinWork (a i)) s := by
  apply Writes.mono (t:=fun i => AG.sampleRows (a i)*steps (a i).Q (sampleTime (a i)))
    _ (fun _ => sample_time _)
  apply Writes.times h.sampleRows (fun i => Nat.mul_pos (a i).qp (Nat.succ_pos _))
  intro J g f u hf hu hi
  have b := h.pull hf
  apply Writes.nat (t:=fun i => sampleTime (a (f i))) b.Q
  constructor
  intro K l m r hm hr _
  have hl := hf.trans hm
  have hv := (h.pull hl).toScalars.sample (fun _ => ht _) (hx.pull hl)
    ((hu.div b.tileSpan).pull hm)
    (fun i => Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (tileSpan_pos _)).mpr (hi (m i))))
    ((hu.mod b.tileSpan).pull hm) hr (hk.pull hl)
  apply Eval.congr hv
  intro i
  rw [(h.pull hl).width]; rfl

variable {U : I → Tile}

theorem Timing.fillTile (h : Timing e a) (ht : ∀ i, Suitable (a i) (U i))
    (hu : ∃ t, ∀ i, U i=t)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X) (hk : Know e k) :
    Writes e (fun i => sampleSpace (a i)) (fun i => tileSamples (a i) (U i) (X i) (k i))
      (fun i => thinWork (a i)) s := by
  obtain ⟨t,ht'⟩ := hu
  exact (h.cacheTile (T:=t) (s:=s) (fun i => ht' i ▸ ht i) hx hk).congr
    (fun i => by rw [ht']; exact fun _ _ => rfl)

theorem Timing.sample_read (h : Timing e a)
    (c : Cached e (fun i => sampleSpace (a i)) (fun i => tileSamples (a i) (U i) (X i) (k i)))
    (hj : Know e j) (hp : Know e p) (hr : Know e r)
    (hl : ∀ i, j i≤(a i).H.depth) (hi : ∀ i, p i<AG.tileSpan (a i))
    (hb : ∀ i, r i<(a i).Q) :
    RingKnow e (fun i => sample (a i) (U i) (X i) (k i) (j i) (p i) (r i)) := by
  have hu i : pair (AG.tileSpan (a i)) (j i) (p i)<AG.sampleRows (a i) :=
    pair_lt (Nat.lt_succ_of_le (hl i)) (hi i)
  have hk := (hj.addr.pair hp.addr h.tileSpan.addr h.room).know
    ((h.square (x:=fun i => AG.sampleRows (a i)) (fun _ => rows_small _)).le
      (fun i => Nat.le_of_lt (hu i)))
  have ht := Cached.pair (v:=fun i => sampleWord (a i) (U i) (X i) (k i)) c h.room h.Q
    hk hu hr hb
  apply Know.congr ht
  intro i; simp only [sampleWord,pair_fst (hi i),pair_snd (hi i),h.width]

end RangeMode.AG
