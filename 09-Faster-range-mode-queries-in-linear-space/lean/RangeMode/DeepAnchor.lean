module

public import RangeMode.DeepClass

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Frame

def quotient (b : Frame) (P : Prefixes) : Book :=
  fun g k => P k (g*b.M)/b.M

def active (b : Frame) (P : Prefixes) : Nat → Mask :=
  fun g k => decide (P k ((g+1)*b.M)-P k (g*b.M) ≤ b.M)

def fine (b : Frame) (P : Prefixes) : Book :=
  fun i k => min (b.R-1) (P k i-b.M*b.quotient P (b.anchor i) k)

def source (b : Frame) (P : Prefixes) : Source :=
  ⟨b.quotient P,b.active P,b.fine P⟩

structure Monotone (b : Frame) (P : Prefixes) : Prop where
  wide : 2*b.M ≤ b.R
  mono : ∀ k < b.p.D, ∀ i j, i ≤ j → P k i ≤ P k j
  bound : ∀ k < b.p.D, ∀ i, P k i < 2^b.p.l

theorem source_ok {b : Frame} {P : Prefixes} (h : b.Monotone P) :
    b.Fits (b.source P) :=
  ⟨fun _ _ k hk => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (h.bound _ hk _),
   fun _ _ _ _ => Nat.lt_of_le_of_lt (Nat.min_le_left (b.R-1) _)
    (Nat.sub_lt b.hr (by decide))⟩

theorem region (b : Frame) (i : Nat) : b.anchor i*b.M ≤ i ∧ i < (b.anchor i+1)*b.M :=
  ⟨Nat.div_mul_le_self i b.M,(Nat.div_lt_iff_lt_mul b.hm).mp (Nat.lt_succ_self _)⟩

theorem fine_spec {b : Frame} {P : Prefixes} {i k : Nat}
    (h : b.Monotone P) (hk : k < b.p.D) (ha : b.active P (b.anchor i) k) :
    P k i = b.M*b.quotient P (b.anchor i) k+b.fine P i k ∧ b.fine P i k < 2*b.M := by
  have hs := b.region i
  have hu := h.mono _ hk _ _ hs.1
  have hv := h.mono _ hk _ _ (Nat.le_of_lt hs.2)
  have he := Nat.mod_add_div (P k (b.anchor i*b.M)) b.M
  have hl := Nat.mod_lt (P k (b.anchor i*b.M)) b.hm
  have := h.wide
  simp only [active,decide_eq_true_eq] at ha
  unfold fine quotient; omega

def coarse (b : Frame) (P : Prefixes) (g h k : Nat) :=
  if b.active P g k && b.active P h k then b.quotient P h k-b.quotient P g k else 0

def champ (b : Frame) (P : Prefixes) (g h : Nat) :=
  Directory.champion (b.coarse P g h) b.p.D

def center (b : Frame) (P : Prefixes) (g h : Nat) :=
  b.coarse P g h (b.champ P g h)

def coarsePair (b : Frame) (P : Prefixes) (i j k : Nat) :=
  b.coarse P (b.anchor i) (b.anchor j) k

def good (b : Frame) (P : Prefixes) (i j k : Nat) := b.viable (b.source P) i j k

theorem center_lt {b : Frame} {P : Prefixes} (h : b.Monotone P) (hd : 0 < b.p.D) (g a : Nat) :
    b.center P g a < 2^b.p.l := by
  have hv : b.champ P g a < b.p.D := (Directory.champion_spec hd _).1
  have hh := h.bound _ hv (a*b.M)
  have hu := Nat.div_le_self (P (b.champ P g a) (a*b.M)) b.M
  unfold center coarse quotient; split
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hu hh)
  · exact Nat.pow_pos (by decide)

theorem coarse_good {b : Frame} {P : Prefixes} {i j k : Nat}
    (h : b.Monotone P) (hk : k < b.p.D) (hij : i ≤ j) (hv : b.good P i j k) :
    b.quotient P (b.anchor i) k + b.coarsePair P i j k = b.quotient P (b.anchor j) k := by
  have hu : b.anchor i ≤ b.anchor j := Nat.div_le_div_right hij
  have he : b.quotient P (b.anchor i) k ≤ b.quotient P (b.anchor j) k :=
    Nat.div_le_div_right (h.mono k hk _ _ (Nat.mul_le_mul_right _ hu))
  rw [coarsePair,coarse,ite_eq_left (show (b.active P (b.anchor i) k &&
    b.active P (b.anchor j) k) = true from hv)]
  omega

theorem value_good {b : Frame} {P : Prefixes} {i j k c : Nat}
    (h : b.Monotone P) (hk : k < b.p.D) (hij : i ≤ j) (hv : b.good P i j k)
    (he : b.quotient P (b.anchor i) k+c = b.quotient P (b.anchor j) k) :
    score P i j k+b.fine P i k = b.M*c+b.fine P j k ∧
    score P i j k < b.M*c+2*b.M ∧ b.M*c < score P i j k+2*b.M := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hv
  have hi := fine_spec h hk (i := i) ha
  have hj := fine_spec h hk (i := j) hb
  have := h.mono k hk _ _ hij
  rw [← he,Nat.mul_add] at hj
  unfold score; omega

theorem far_loses {b : Frame} {P : Prefixes} {i j k : Nat}
    (h : b.Monotone P) (hk : k < b.p.D) (hij : i ≤ j) (hv : b.good P i j k)
    (hf : b.coarsePair P i j k+4 ≤ b.center P (b.anchor i) (b.anchor j)) :
    ∃ z < b.p.D, score P i j k < score P i j z := by
  let z := b.champ P (b.anchor i) (b.anchor j)
  have hz : z < b.p.D := (Directory.champion_spec (Nat.zero_lt_of_lt hk) _).1
  change b.coarsePair P i j k+4 ≤ b.coarsePair P i j z at hf
  have hg : b.good P i j z := by
    unfold coarsePair coarse at hf
    by_cases h' : (b.active P (b.anchor i) z && b.active P (b.anchor j) z) = true
    · exact h'
    · rw [ite_eq_right h'] at hf; omega
  have he := value_good h hk hij hv (coarse_good h hk hij hv)
  have he' := value_good h hz hij hg (coarse_good h hz hij hg)
  have hu := Nat.mul_le_mul_left b.M hf
  rw [Nat.mul_add,Nat.mul_comm b.M 4] at hu
  exact ⟨z,hz,by omega⟩

end Frame

end RangeMode.Deep
