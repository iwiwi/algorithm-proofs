module

public import RangeMode.RefGreedy

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Offsets in [0,t*base) encoded as sorted high digits and packed low digits. -/
structure Format where
  t : Nat
  base : Nat
  a : Nat
  ht : 0 < t
  hb : 0 < base
  ha : 0 < a
  slots : a ≤ t

def Range (n : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ i ∈ xs, i < n

theorem Range.sub {n : Nat} {xs ys : List Nat} (h : Range n xs)
    (hy : ys.Sublist xs) : Range n ys :=
  ⟨h.1.sublist hy, fun _ hi => h.2 _ (hy.subset hi)⟩

theorem Range.take {n : Nat} {xs : List Nat} (h : Range n xs) (a : Nat) :
    Range n (xs.take a) := h.sub (List.take_sublist ..)

theorem Range.drop {n : Nat} {xs : List Nat} (h : Range n xs) (a : Nat) :
    Range n (xs.drop a) := h.sub (List.drop_sublist ..)

namespace Format

def n (p : Format) := p.t*p.base
def low (p : Format) := p.base^p.a
def masks (p : Format) := 2^(2*p.t)
def size (p : Format) := (p.a+1)*p.masks*p.low

theorem lp (p : Format) : 0 < p.low := Nat.pow_pos p.hb
theorem mp (p : Format) : 0 < p.masks := Nat.pow_pos (by decide)
theorem sp (p : Format) : 0 < p.size := Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) p.mp) p.lp

def cell (p : Format) (xs : List Nat) (i : Nat) := xs[i]?.getD p.n
def top (p : Format) (xs : List Nat) (i : Nat) := p.cell xs i / p.base
def rest (p : Format) (xs : List Nat) (i : Nat) := p.cell xs i % p.base
def bits (p : Format) (xs : List Nat) := Unary.chunk p.t (p.top xs) (2*p.t) 0
def code (p : Format) (xs : List Nat) :=
  pair p.low (pair p.masks xs.length (p.bits xs)) (encode p.base p.a (p.rest xs))

def len (p : Format) (v : Nat) := v/p.low/p.masks
def elem (p : Format) (v i : Nat) :=
  Contour.selectVal p.t (v/p.low%p.masks) i * p.base + lane p.base (v%p.low) i
def read (p : Format) (v : Nat) := (List.range (p.len v)).map (p.elem v)

theorem bits_lt (p : Format) (xs : List Nat) : p.bits xs < p.masks := Unary.chunk_lt ..

theorem low_lt (p : Format) (xs : List Nat) :
    encode p.base p.a (p.rest xs) < p.low :=
  encode_lt fun _ _ => Nat.mod_lt _ p.hb

theorem code_lt {p : Format} {xs : List Nat} (h : xs.length ≤ p.a) :
    p.code xs < p.size := pair_lt (pair_lt (Nat.lt_succ_of_le h) (p.bits_lt _)) (p.low_lt _)

theorem empty_lt (p : Format) : p.code [] < p.size := code_lt (Nat.zero_le _)

theorem len_le {p : Format} {v : Nat} (h : v < p.size) : p.len v ≤ p.a :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p.mp).mpr ((Nat.div_lt_iff_lt_mul p.lp).mpr h))

theorem len_code (p : Format) (xs : List Nat) : p.len (p.code xs) = xs.length := by
  rw [len,code,pair_fst (p.low_lt xs),pair_fst (p.bits_lt xs)]

theorem read_len (p : Format) (v : Nat) : (p.read v).length = p.len v := by simp [read]

theorem spec {p : Format} {xs : List Nat} (hx : Range p.n xs) :
    Unary.Row p.t (p.top xs) := by
  have bound (i : Nat) : p.cell xs i ≤ p.n := by
    unfold cell
    by_cases h : i < xs.length
    · rw [List.getElem?_eq_getElem h]
      exact Nat.le_of_lt (hx.2 _ (List.getElem_mem h))
    · rw [List.getElem?_eq_none (by omega)]; exact Nat.le_refl _
  constructor
  · intro i j hij _
    apply Nat.div_le_div_right
    by_cases h : j < xs.length
    · by_cases e : i = j
      · subst i; exact Nat.le_refl _
      · have h' : i < xs.length := by omega
        simp only [cell,List.getElem?_eq_getElem h',List.getElem?_eq_getElem h,Option.getD_some]
        exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hx.1 i j h' h (by omega))
    · rw [show p.cell xs j = p.n by simp [cell,List.getElem?_eq_none (by omega : xs.length ≤ j)]]
      exact bound i
  · intro i _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) (bound i)) p.hb

theorem read_at {p : Format} {xs : List Nat} (h : xs.length ≤ p.a) (hx : Range p.n xs)
    {i : Nat} (hi : i < xs.length) : p.elem (p.code xs) i = xs[i] := by
  have hu := Nat.lt_of_lt_of_le hi h
  rw [elem,code,pair_fst (p.low_lt xs),pair_snd (p.bits_lt xs),pair_snd (p.low_lt xs),
    bits,Contour.selectVal_ok (spec hx) (Nat.lt_of_lt_of_le hu p.slots),
    read_lane (f := p.rest xs) (fun _ _ => Nat.mod_lt _ p.hb) hu,top,rest,Nat.div_add_mod',cell,List.getElem?_eq_getElem hi]
  rfl

theorem decode {p : Format} {xs : List Nat} (h : xs.length ≤ p.a) (hx : Range p.n xs) :
    p.read (p.code xs) = xs := by
  unfold read
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,p.len_code])
  intro i _ hi
  rw [List.getElem_map,List.getElem_range]
  exact read_at h hx hi

end Format

end RangeMode.Sift
