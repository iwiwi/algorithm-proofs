module

public import RangeMode.CrossHalving

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- Distinct keys in one coarse block, with their ranks at its
start and at each cut within the block. -/
structure Batch where
  heads : Strip
  atCut : Nat → Vec

def blank : Point := ⟨0,0,0,false⟩
def heated (x : Batch) : Mask := fun k => (x.heads k).hot

namespace Spec

def extract (s : Spec) (x : Batch) (u : Nat) : Strip := fun k =>
  if k < s.m then {x.heads k with rank := x.atCut u k} else blank

structure Safe (s : Spec) (x : Batch) : Prop where
  sparse : countHot s.m x.heads ≤ s.B
  cold : ∀ u < s.w, ∀ k < s.m, (x.heads k).hot = false →
    (x.heads k).rank ≤ x.atCut u k ∧ x.atCut u k ≤ (x.heads k).rank+s.U

def record (x : Batch) (k : Nat) : Mem := fun h =>
  if h = 0 then (x.heads k).id else if h = 1 then (x.heads k).key else
  if h = 2 then (x.heads k).rank else if h = 3 then bit (heated x k) else weight k (heated x)

def delta (s : Spec) (x : Batch) (u i j : Nat) :=
  let k := pair s.w i j
  min s.U (x.atCut u k-(x.heads k).rank)

def payload (s : Spec) (z : Nat) (x : Batch) (u : Nat) :=
  append s.B (fun i => s.bundle z (s.sliceAt (s.extract x u) i))
    (append s.B (fun i => encode (s.U+1) s.w (s.delta x u i))
      (fun l => x.atCut u (whereAt s.m (heated x) l)))

def frameSize (s : Spec) := s.B+(s.B+s.B)
def batchSize (s : Spec) := s.m*5+s.w*s.frameSize

def batch (s : Spec) (z : Nat) (x : Batch) : Mem :=
  append (s.m*5) (pack 5 (record x)) (pack s.frameSize (s.payload z x))

def labels (s : Spec) (m : Mem) (u : Nat) :=
  view (view m (s.m*5)) (u*s.frameSize)

def rankOf (s : Spec) (m r : Mem) (k : Nat) :=
  let d := view m s.B
  if r 3 = 1 then (view d s.B (r 4).toNat).toNat
  else (r 2).toNat + lane (s.U+1) (d (k/s.w)).toNat (k%s.w)

def get (s : Spec) (m : Mem) (u : Nat) : Strip := fun k =>
  if k < s.m then
    let r := view m (k*5)
    ⟨(r 0).toNat,(r 1).toNat,s.rankOf (s.labels m u) r k,decide (r 3 = 1)⟩
  else blank

theorem payload_ok {s : Spec} {x : Batch} {z u : Nat} {m : Mem}
    (hm : Agrees s.batchSize m (s.batch z x)) (hu : u < s.w) :
    Agrees s.frameSize (s.labels m u) (s.payload z x u) :=
  pack_at (right_part hm) hu

theorem labels_ok {s : Spec} {x : Batch} {z u : Nat} {m : Mem}
    (hm : Agrees s.batchSize m (s.batch z x)) (hu : u < s.w) :
    s.Padded z (s.extract x u) (s.labels m u) := left_part (payload_ok hm hu)

theorem rank_ok {s : Spec} {x : Batch} {z u k : Nat} {m : Mem}
    (h : s.Safe x) (hm : Agrees s.batchSize m (s.batch z x)) (hu : u < s.w) (hk : k < s.m) :
    s.rankOf (s.labels m u) (view m (k*5)) k = x.atCut u k := by
  have hr := pack_at (left_part hm) hk
  have hh := right_part (payload_ok hm hu)
  have hp : view m (k*5) 3 = bit (heated x k) := hr 3 (by decide)
  cases he : heated x k with
  | true =>
    have hl := Nat.lt_of_lt_of_le (weight_strict hk he) h.sparse
    rw [rankOf,hp,bit_eq he,ite_eq_left (by decide),hr 4 (by decide)]
    change (view (view (s.labels m u) s.B) s.B ((weight k (heated x) : Int).toNat)).toNat = _
    rw [Int.toNat_natCast,right_part hh _ hl]
    simp only [Int.toNat_natCast,whereAt_ok hk he]
  | false =>
    obtain ⟨hl,hv⟩ := h.cold u hu k hk he
    have hi : k/s.w < s.B := (Nat.div_lt_iff_lt_mul s.hw).mpr hk
    have hj := Nat.mod_lt k s.hw
    have hb (j : Nat) (_ : j < s.w) : s.delta x u (k/s.w) j < s.U+1 :=
      Nat.lt_succ_of_le (Nat.min_le_left _ _)
    rw [rankOf,hp,he,ite_eq_right (by decide),hr 2 (by decide),left_part hh _ hi,Int.toNat_natCast,
      read_lane hb hj]
    simp only [delta,Rule.pair_eta]
    change (x.heads k).rank+min s.U (x.atCut u k-(x.heads k).rank) = _
    omega

theorem get_ok {s : Spec} {x : Batch} {z u : Nat} {m : Mem}
    (h : s.Safe x) (hm : Agrees s.batchSize m (s.batch z x)) (hu : u < s.w) :
    s.get m u = s.extract x u := by
  funext k
  unfold get extract; split
  · rename_i hk
    have hr := pack_at (left_part hm) hk
    have hp : view m (k*5) 3 = bit (heated x k) := hr 3 (by decide)
    dsimp only
    rw [rank_ok h hm hu hk,hr 0 (by decide),hr 1 (by decide),hp]
    change Point.mk ((x.heads k).id : Int).toNat ((x.heads k).key : Int).toNat (x.atCut u k)
      (decide (((bit (x.heads k).hot) : Int) = 1)) = _
    cases (x.heads k).hot <;> rfl
  · rfl

end Spec

end RangeMode.Cross
