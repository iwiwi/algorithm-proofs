module

public import RangeMode.DeepNeighbor

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- A full comparison of one block in w small table probes. -/
theorem concat_words (b u n : Nat) (x : Vec) :
    encode b (u+n) x = b^u*encode b n (fun i => x (u+i)) + encode b u x := by
  induction u generalizing x with
  | zero => simp [encode]
  | succ u ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.pow_succ']
    simp only [Nat.succ_add,Nat.add_succ,Nat.add_zero,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def segment (u j : Nat) (x : Vec) : Vec := fun i => x (pair u j i)

theorem chunks (b u w : Nat) (x : Vec) :
    encode (b^u) w (fun j => encode b u (segment u j x)) = encode b (w*u) x := by
  induction w generalizing x with
  | zero => simp [encode]
  | succ w ih =>
    have he (j : Nat) : segment u (j+1) x = segment u j (fun i => x (u+i)) := by
      funext i; simp only [segment,pair,Nat.succ_mul]; congr 1; omega
    have hz : segment u 0 x = x := by funext i; simp [segment,pair]
    rw [encode,Nat.succ_mul,Nat.add_comm (w*u),concat_words,hz]
    simp only [he,ih]

def compareSize (t : Nat) := 2^t * 2^t

def two (w u a b : Nat) :=
  maskWord u (fun i => decide (lane (2^w) a i = lane (2^w) b i))

def compareTable (t w : Nat) : Mem :=
  fun z => two w (t/w) (z/2^t) (z%2^t)

def rescueSide (t w : Nat) (x : Vec) : Mem :=
  fun j => encode (2^w) (t/w) (segment (t/w) j x)

def rescue (t w : Nat) (tab a b : Mem) :=
  encode (2^(t/w)) w (fun j => (tab (pair (2^t) (a j).toNat (b j).toNat)).toNat)

def equalWord (t : Nat) (x y : Vec) := maskWord t (fun i => decide (x i = y i))

theorem rescue_spec {t w : Nat} {x y : Vec} {tab a b : Mem}
    (h : w*(t/w) = t) (hx : Bounded t w x) (hy : Bounded t w y)
    (ht : Agrees (compareSize t) tab (compareTable t w))
    (ha : Agrees w a (rescueSide t w x)) (hb : Agrees w b (rescueSide t w y)) :
    rescue t w tab a b = equalWord t x y := by
  let bitVec : Vec := fun i => bit (decide (x i = y i))
  have he : encode (2^(t/w)) w (fun j => encode 2 (t/w) (segment (t/w) j bitVec)) =
      equalWord t x y := by rw [chunks,h]; rfl
  apply Eq.trans _ he
  apply encode_eq
  intro j hj
  have hi (i : Nat) (hh : i < t/w) : pair (t/w) j i < t :=
    Nat.lt_of_lt_of_eq (pair_lt hj hh) h
  have fx (i : Nat) (hh : i < t/w) := hx _ (hi i hh)
  have fy (i : Nat) (hh : i < t/w) := hy _ (hi i hh)
  have xa : (a j).toNat = encode (2^w) (t/w) (segment (t/w) j x) := by rw [ha j hj]; rfl
  have yb : (b j).toNat = encode (2^w) (t/w) (segment (t/w) j y) := by rw [hb j hj]; rfl
  have hu : (2^w)^(t/w) = 2^t := by rw [← Nat.pow_mul,h]
  have ca : (a j).toNat < 2^t := by rw [xa]; exact Nat.lt_of_lt_of_eq (encode_lt fx) hu
  have cb : (b j).toNat < 2^t := by rw [yb]; exact Nat.lt_of_lt_of_eq (encode_lt fy) hu
  rw [ht _ (pair_lt ca cb)]
  simp only [compareTable,pair_fst cb,pair_snd cb,two,Int.toNat_natCast]
  rw [xa,yb]
  apply encode_eq
  intro i hii
  have ex : lane (2^w) (encode (2^w) (t/w) (segment (t/w) j x)) i = x (pair (t/w) j i) :=
    read_lane (f := segment (t/w) j x) fx hii
  have ey : lane (2^w) (encode (2^w) (t/w) (segment (t/w) j y)) i = y (pair (t/w) j i) :=
    read_lane (f := segment (t/w) j y) fy hii
  simp only [ex,ey]; rfl

end RangeMode.Deep
