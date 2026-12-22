module

public import RangeMode.DeepIntern

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

def weight (n : Nat) (S : Mask) := total n (fun i => bit (S i))

theorem weight_mono (S : Mask) {i j : Nat} (h : i ≤ j) : weight i S ≤ weight j S := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem weight_strict {S : Mask} {i j : Nat} (h : i < j) (hs : S i) :
    weight i S < weight j S := by
  have hv := weight_mono S (show i+1 ≤ j from h)
  unfold weight at *
  rw [total,bit_eq hs] at hv
  exact hv

def whereAt (t : Nat) (S : Mask) (r : Nat) :=
  Directory.champion (fun j => bit (S j && decide (weight j S = r))) t

theorem whereAt_ok {S : Mask} {i t : Nat} (hi : i < t) (hs : S i) :
    whereAt t S (weight i S) = i := by
  let r := weight i S
  let j := whereAt t S r
  let f := fun k => bit (S k && decide (weight k S = r))
  have hu : f i ≤ f j := (Directory.champion_spec (Nat.zero_lt_of_lt hi) f).2 _ hi
  have he : S j ∧ weight j S = weight i S := by
    by_cases hj : S j ∧ weight j S = r
    · exact hj
    · simp only [f,bit,Bool.and_eq_true,decide_eq_true_eq,ite_eq_right hj,hs,show weight i S = r from rfl] at hu
      simp at hu
  change j = i
  by_cases hi' : i < j
  · have := weight_strict hi' hs; omega
  by_cases hj' : j < i
  · have := weight_strict hj' he.1; omega
  omega

def neqMask (x y : Vec) : Mask := fun i => decide (x i ≠ y i)
def distance (t : Nat) (x y : Vec) := weight t (neqMask x y)

def neighbors (t : Nat) := 2^(2*t)

def variant (t w : Nat) (x : Vec) (z : Nat) : Vec :=
  let s := marked (z/2^t)
  fun i => if s i then lane (2^w) (z%2^t) (weight i s) else x i

theorem variant_complete {t w : Nat} {x y : Vec} (_hw : 0 < w) (hy : Bounded t w y)
    (hd : distance t x y ≤ t/w) :
    ∃ z < neighbors t, ∀ i < t, variant t w x z i = y i := by
  let S := neqMask x y
  let a := maskWord t S
  let f := fun j => y (whereAt t S j)
  have hb (j : Nat) (_ : j < t/w) : f j < 2^w := by
    by_cases ht : t = 0
    · subst t; simp at *
    exact hy _ (Directory.champion_spec (by omega : 0 < t) _).1
  let b := encode (2^w) (t/w) f
  have hl : b < 2^t := by
    have he := encode_lt hb
    rw [← Nat.pow_mul,Nat.mul_comm w] at he
    exact Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
  refine ⟨pair (2^t) a b,?_,?_⟩
  · rw [neighbors,Nat.two_mul,Nat.pow_add]
    exact pair_lt (maskWord_lt t S) hl
  intro i hi
  have he : weight i (marked a) = weight i S := total_congr (fun j hj =>
    congrArg bit (maskWord_at (by omega : j < t) S))
  simp only [variant,pair_fst hl,pair_snd hl,he,show marked a i = S i from maskWord_at hi S]
  cases hi' : S i with
  | false =>
    have huv : decide (x i ≠ y i) = false := hi'
    simp at huv
    exact huv
  | true =>
    have hr := Nat.lt_of_lt_of_le (weight_strict hi hi') hd
    simp only [ite_true,b,read_lane hb hr,f,whereAt_ok hi hi']

def bookCodes (G t w : Nat) (Y : Book) (x : Vec) : Vec :=
  fun z => name G t Y (variant t w x z)

def addrBits (t : Nat) := 4*t+3

theorem enough (t : Nat) : 6*(neighbors t*neighbors t) < 2^(addrBits t) := by
  rw [neighbors,← Nat.pow_add,addrBits,Nat.add_comm _ 3,Nat.pow_add _ 3,
    show 2*t+2*t = 4*t by omega]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))

def nearTable (l G t w : Nat) (Y : Book) (x out : Vec) :=
  dict l (addrBits t) (neighbors t) (bookCodes G t w Y x) out

def nearRead (l t : Nat) (m : Mem) (id : Nat) := accessDict l (addrBits t) m id

theorem nearRead_spec {l G t w j : Nat} {x out : Vec} {Y : Book} {m : Mem}
    (hs : addrBits t ≤ l) (hu : G ≤ 2^l) (hw : 0 < w)
    (hm : Agrees (dictSize (addrBits t)) m (nearTable l G t w Y x out))
    (hj : j < G) (hy : Bounded t w (Y j)) :
    let id := name G t Y (Y j)
    match nearRead l t m id with
    | some a => a = out id
    | none => t/w < distance t x (Y j) := by
  intro id
  have hb : Bounded (neighbors t) l (bookCodes G t w Y x) :=
    fun _ _ => Nat.lt_of_lt_of_le (name_lt (Nat.zero_lt_of_lt hj) _ _ _) hu
  have he := access_spec hm hs hb (enough t) id
  unfold nearRead
  split
  · rename_i h; rw [h] at he; exact he
  · rename_i h; rw [h] at he
    apply Nat.lt_of_not_le
    intro hd
    obtain ⟨z,hz,hx⟩ := variant_complete hw hy hd
    exact he z hz (name_congr hx G Y)

end RangeMode.Deep
