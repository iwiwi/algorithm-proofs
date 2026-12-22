module

public import RangeMode.DeepRapid
public import RangeMode.ContourShelf

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits Fringe

namespace Frame

def shelfSize (b : Frame) (n : Nat) :=
  Contour.selWords b.p.t + n*Contour.rowWords (b.Q/b.p.t)

def shelf (b : Frame) (X : Book) : Mem :=
  append (Contour.selWords b.p.t) (Contour.selTable b.p.t)
    (pack (Contour.rowWords (b.Q/b.p.t)) (fun k => Contour.rowMem (b.Q/b.p.t) b.p.t (X k)))

def extract (b : Frame) (m : Mem) (k i : Nat) :=
  let a := view m (Contour.selWords b.p.t)
  Contour.atRow (b.Q/b.p.t) b.p.t m (view a (k*Contour.rowWords (b.Q/b.p.t))) i

theorem extract_eq {b : Frame} {n k i : Nat} {X : Book} {m : Mem}
    (ht : b.p.t ∣ b.Q) (hm : Agrees (b.shelfSize n) m (b.shelf X))
    (hk : k < n) (hi : i < b.Q) (hx : Contour.Row b.Q (X k)) :
    b.extract m k i = X k i :=
  Contour.atRow_ok hx b.p.ht (Nat.div_mul_cancel ht).symm (left_part hm)
    (pack_at (right_part hm) hk) hi

def tooHigh (b : Frame) (P : Prefixes) : Mask := fun k => decide (b.Q < P k b.Q)
def capColumn (b : Frame) (P : Prefixes) : Book := fun k i => min b.Q (P k i)

theorem many_high {b : Frame} {P : Prefixes} {B : Nat} (hq : 0 < b.Q) (h : b.Profiles B P) :
    weight b.p.D (b.tooHigh P) ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ hq
  apply Nat.le_trans _ h.mass
  rw [weight,← total_scale]
  apply total_le; intro k _
  simp only [bit,tooHigh,decide_eq_true_eq]
  split
  · rw [Nat.mul_one]; omega
  · rw [Nat.mul_zero]; omega

def columnsSize (b : Frame) (B : Nat) :=
  b.p.D + (b.p.D + (b.shelfSize b.p.D + B*b.Q))

def columns (b : Frame) (P : Prefixes) : Mem :=
  append b.p.D (fun k => P k b.Q)
    (append b.p.D (fun k => weight k (b.tooHigh P))
      (append (b.shelfSize b.p.D) (b.shelf (b.capColumn P))
        (pack b.Q fun a i => P (whereAt b.p.D (b.tooHigh P) a) i)))

def readCount (b : Frame) (m : Mem) : Prefixes := fun k i =>
  let z := (m k).toNat
  let addr := view m b.p.D
  let capped := view addr b.p.D
  let large := view capped (b.shelfSize b.p.D)
  if b.p.D ≤ k then 0
  else if b.Q ≤ i then z
  else if b.Q < z then (view large ((addr k).toNat*b.Q) i).toNat
  else b.extract capped k i

theorem readCount_spec {b : Frame} {P : Prefixes} {B : Nat} {m : Mem}
    (ht : b.p.t ∣ b.Q) (h : b.Profiles B P)
    (hm : Agrees (b.columnsSize B) m (b.columns P)) :
    b.readCount m = P := by
  funext k i
  dsimp only [readCount]
  by_cases hk : b.p.D ≤ k
  · rw [ite_eq_left hk,h.pad k i hk]
  have hk' : k < b.p.D := by omega
  rw [ite_eq_right hk,left_part hm k hk',Int.toNat_natCast]
  by_cases hi : b.Q ≤ i
  · rw [ite_eq_left hi,h.tail k i hi]
  have hb := right_part hm
  have hc := right_part hb
  rw [ite_eq_right hi]
  split
  · rename_i hl
    have he : b.tooHigh P k := decide_eq_true hl
    have ha := Nat.lt_of_lt_of_le (weight_strict hk' he) (many_high (by omega) h)
    rw [left_part hb k hk',Int.toNat_natCast,pack_at (right_part hc) ha i (by omega),
      whereAt_ok hk' he,Int.toNat_natCast]
  · rename_i hl
    have ho : Contour.Row b.Q (b.capColumn P k) := by
      constructor
      · intro u v h'
        have := h.mono k hk' _ _ h'
        unfold capColumn; omega
      · intro u; exact Nat.min_le_left _ _
    rw [extract_eq ht (left_part hc) hk' (by omega) ho]
    have := h.mono k hk' i b.Q (by omega)
    unfold capColumn; omega

def upperSize (b : Frame) (B : Nat) := b.columnsSize B+b.contestSize B

def upperData (b : Frame) (B : Nat) (P : Prefixes) :=
  append (b.columnsSize B) (b.columns P) (b.contest B P)

def high (b : Frame) (B : Nat) (keys m : Mem) (i j : Nat) : Work Best :=
  let P := b.readCount m
  let a := b.elect B P (view m (b.columnsSize B)) i j
  ⟨⟨(keys a.val).toNat,score P i j a.val⟩,a.time+1024⟩

theorem high_spec {b : Frame} {P : Prefixes} {B i j : Nat} {m keys : Mem}
    (he : b.Enabled) (ht : b.p.t ∣ b.Q) (h : b.Profiles B P)
    (hm : Agrees (b.upperSize B) m (b.upperData B P)) (hi : i ≤ j) (hj : j < b.Q) :
    let a := b.high B keys m i j
    (∃ k, b.Wins P i j k ∧ a.val.key = (keys k).toNat ∧ a.val.freq = score P i j k) ∧
    a.time ≤ b.highTime B+1024 := by
  have hv := elect_spec he h (right_part hm) hi hj
  have hu := elect_time he h (right_part hm) hi hj
  dsimp only [high]
  rw [readCount_spec ht h (left_part hm)]
  exact ⟨⟨_,hv,rfl,rfl⟩,Nat.add_le_add_right hu _⟩

end Frame

end RangeMode.Deep
