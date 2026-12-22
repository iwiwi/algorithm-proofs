module

public import RangeMode.TintQuery

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

theorem average_load {d l t c k K : Nat} {x y : Vec} (hk : 0 < k)
    (hK : Run.constant k ^ (2^k) * 2^(l+1) ≤ K^k)
    (hx : Deep.Bounded d l x) (hy : Deep.Bounded d l y) (hc : c < 2^l) :
    total (startMod t) (fun z => load d c x y (startMod t+z)) ≤ d*K := by
  unfold load
  rw [total_flip]
  apply total_bound
  intro i hi
  by_cases he : x i+c = y i
  · simp [spurious,he,bit,total_const]
  let v := ((x i : Int)+c-y i).natAbs
  have lo : 0 < v := by unfold v; omega
  have up : v ≤ 2^(l+1) := by
    have := hx i hi; have := hy i hi
    rw [Nat.pow_succ]; unfold v; omega
  have hd := Run.one_divisor (m := 1) (h := startMod t) hk lo
    (Nat.le_trans (Nat.mul_le_mul_left _ up) hK)
  simp only [Nat.one_mul,Nat.one_dvd,decide_true,show bit true = 1 from rfl,Nat.mul_one] at hd
  apply Nat.le_trans _ hd
  apply count_le; intro a _ hh
  simp only [spurious,decide_eq_true_eq] at hh
  exact decide_eq_true (Int.ofNat_dvd_left.mp ((Run.residue_eq (x i) c (y i) (startMod t+a)).mp
    (by rw [← Nat.add_mod]; exact hh.1)))

def floorMod (p : Kit) := startMod (2*p.t)

theorem enough {p : Kit} {L : Nat} (hg : Register L p.t) {x y : Vec} {c : Nat}
    (hx : Deep.Bounded p.span L x) (hy : Deep.Bounded p.span L y) (hc : c < 2^L) :
    total (floorMod p) (fun z => load p.span c x y (floorMod p+z)) ≤ floorMod p*p.B := by
  obtain ⟨k,K,hk,hK,ht⟩ := hg
  apply Nat.le_trans (average_load hk hK hx hy hc)
  have hs : p.t^4*K ≤ floorMod p := by
    have hq : p.t*p.t ≤ 2^p.t := by
      have ht : 8*p.r ≤ p.t := (p.index 0).tall
      change 2^p.r * 2^p.r ≤ _
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hb := Nat.mul_le_mul hq ht
    have := p.tp
    rw [startMod,← Nat.pow_add,show p.t+(p.t-1)=2*p.t-1 by omega] at hb
    conv => lhs; rw [show p.t^4=p.t*p.t*(p.t*p.t) by
      rw [show (4:Nat)=2+2 by decide,Nat.pow_add,Nat.pow_two],Nat.mul_assoc (p.t*p.t)]
    exact hb
  rw [p.span_eq,Nat.mul_assoc,Nat.mul_comm (floorMod p)]
  exact Nat.mul_le_mul_left _ hs

theorem wide_section (p : Kit) : p.width ≤ p.Z := by
  have ht : 8*p.r ≤ p.t := (p.index 0).tall
  change (2^p.r)^5 ≤ 2^p.t
  rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

end RangeMode.Tint
