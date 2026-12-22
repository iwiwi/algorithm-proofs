module

public import RangeMode.DeepTypes

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Frame

theorem bill_count {b : Frame} {u : Source} {i j m : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q)
    (hp : 0 < m) (hm : m < b.Z) (c a : Nat) :
    entry b.P.d (b.U u m (c%m) a) (b.V u m a) i j =
      ((weight b.p.D (b.validKey u i j m c a) + b.bill u i j c m a : Nat) : Int) := by
  rw [entry,dot,b.hd]
  apply Eq.trans (sumI_congr (fun _ hk => factor_eq hf hi hj hk hp hm c a))
  rw [Euclid.sum_nat,total_add]; rfl

def prodCells (b : Frame) := b.Z*(b.Z*(b.num*b.P.body))

def prodImage (b : Frame) (u : Source) : Mem :=
  pack (b.Z*(b.num*b.P.body)) fun m =>
    pack (b.num*b.P.body) fun s =>
      pack b.P.body fun a => b.P.build (b.U u m s a) (b.V u m a)

def prodTime := 4096

def probe (b : Frame) (u : Source) (mem : Mem) (i j c m a : Nat) :=
  let low := b.num*b.P.body
  let r := view (view (view mem (m*(b.Z*low))) (c%m*low)) (a*b.P.body)
  b.P.query prodTime (b.U u m (c%m) a) (b.V u m a) r i j

def scores (b : Frame) (u : Source) (mem : Mem) (i j c m : Nat) (debt utility : Vec) : Vec :=
  fun a => if debt a < (b.probe u mem i j c m a).val.toNat then utility a+1 else 0

def best (b : Frame) (u : Source) (mem : Mem) (i j c m : Nat) (debt utility : Vec) :=
  Directory.champion (b.scores u mem i j c m debt utility) b.num

def blip (b : Frame) (u : Source) (i j c m a : Nat) :=
  Witness.scan (fun h =>
    ⟨b.validKey u i j m c a (pair b.E (b.group a) h),prodTime⟩) b.E

def billingTime (b : Frame) := 512 + b.num*(b.P.time prodTime + 256) +
  b.E*(16+prodTime)

def measure (b : Frame) (u : Source) (mem : Mem) (i j c m : Nat) (debt utility : Vec) : Work Nat :=
  let a := b.best u mem i j c m debt utility
  let w := b.blip u i j c m a
  ⟨(w.val.map (pair b.E (b.group a))).getD 0,508 +
    total b.num (fun d => (b.probe u mem i j c m d).time+256) + w.time⟩

theorem measure_time (b : Frame) (u : Source) (mem : Mem) (i j c m : Nat)
    (debt utility : Vec) :
    (b.measure u mem i j c m debt utility).time ≤ b.billingTime := by
  have hv := total_bound (n := b.num) (f := fun d => (b.probe u mem i j c m d).time+256)
    (a := b.P.time prodTime+256) (by
      intro d _
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _)
        (b.P.query_time _ _ _ _ _ _)) _)
  have ht (a : Nat) : (b.blip u i j c m a).time ≤ 4+b.E*(16+prodTime) :=
    Witness.scan_time (f := fun h =>
      ⟨b.validKey u i j m c a (pair b.E (b.group a) h),prodTime⟩)
      (t := prodTime) (fun _ => Nat.le_refl _) _
  have := ht (b.best u mem i j c m debt utility)
  dsimp only [measure,billingTime]
  omega

theorem score_eq {b : Frame} {u : Source} {mem : Mem} {i j m a : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q)
    (hp : 0 < m) (hm : m < b.Z)
    (hmem : Agrees b.prodCells mem (b.prodImage u)) (ha : a < b.num) (c : Nat)
    (utility : Vec) :
    b.scores u mem i j c m (b.bill u i j c m) utility a =
      if 0 < weight b.p.D (b.validKey u i j m c a) then utility a+1 else 0 := by
  have hs := Nat.lt_trans (Nat.mod_lt c hp) hm
  have hv := pack_at (pack_at (pack_at hmem hm) hs) ha
  have hq : (b.probe u mem i j c m a).val =
      ((weight b.p.D (b.validKey u i j m c a) + b.bill u i j c m a : Nat) : Int) :=
    (Bulk.Product.preserves (P := b.P) (X := b.U u m (c%m) a) (Y := b.V u m a) hv
      (i := i) (j := j) (by rw [b.hn]; exact hi) (by rw [b.hw]; exact hj) prodTime).1.trans
        (bill_count hf hi hj hp hm c a)
  simp only [scores,hq,Int.toNat_natCast]
  split <;> split <;> omega

theorem eligible {b : Frame} {u : Source} {mem : Mem} {i j c m k a : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q) (hk : k < b.p.D)
    (hp : 0 < m) (hm : m < b.Z) (hmem : Agrees b.prodCells mem (b.prodImage u))
    (ha : a < b.num) (h : b.validKey u i j m c a k) (utility : Vec) :
    let v := b.best u mem i j c m (b.bill u i j c m) utility
    v < b.num ∧ utility a ≤ utility v ∧
    ∃ z < b.p.D, b.validKey u i j m c v z = true := by
  intro v
  obtain ⟨hv,hh⟩ := Directory.champion_spec (Nat.zero_lt_of_lt ha)
    (b.scores u mem i j c m (b.bill u i j c m) utility)
  have hs : 0 < weight b.p.D (b.validKey u i j m c a) :=
    Nat.le_trans (Nat.le_of_eq (bit_eq h).symm)
      (one_term hk (fun k => bit (b.validKey u i j m c a k)))
  have hb : v < b.num := hv
  specialize hh a ha
  rw [score_eq hf hi hj hp hm hmem ha,ite_eq_left hs,
      score_eq hf hi hj hp hm hmem hv] at hh
  split at hh
  · rename_i hn
    exact ⟨hb,Nat.le_of_succ_le_succ hh,count_pos hn⟩
  · omega

end Frame

end RangeMode.Deep
