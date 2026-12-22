module

public import RangeMode.RunChoose

@[expose] public section

/-! Verification of the floor-difference potential. The value lists
are for proof only. The builder evaluates the floor expressions. -/
namespace RangeMode.Run
open Probe

structure Interval where
  lo : Int
  len : Nat

namespace Interval

def hi (g : Interval) : Int := g.lo + g.len - 1

def values (a : Int) : Nat → List Nat
  | 0 => []
  | t+1 => if a+t = 0 then values a t else (a+t).natAbs :: values a t

def ds (g : Interval) := values g.lo g.len

def zero (g : Interval) : Nat := bit (decide (g.lo ≤ 0 ∧ 0 ≤ g.hi))

def floorCount (g : Interval) (m : Nat) : Nat :=
  (g.hi / (m : Int) - (g.lo-1) / (m : Int)).toNat

theorem length (a : Int) (t : Nat) : (values a t).length ≤ t := by
  induction t with
  | zero => simp [values]
  | succ t ih =>
    rw [values]
    split
    · omega
    · rw [List.length_cons]; omega

theorem member (a : Int) (t d : Nat) :
    d ∈ values a t ↔ ∃ x : Int, a ≤ x ∧ x < a+t ∧ x ≠ 0 ∧ x.natAbs = d := by
  induction t with
  | zero =>
    simp only [values,List.not_mem_nil,Int.natCast_zero,Int.add_zero]
    constructor
    · exact False.elim
    · rintro ⟨x,h,h',_⟩; omega
  | succ t ih =>
    rw [values]; split
    · rename_i he
      rw [ih]
      constructor
      · rintro ⟨x,h,h',hn,hd⟩; exact ⟨x,h,by omega,hn,hd⟩
      · rintro ⟨x,h,h',hn,hd⟩; exact ⟨x,h,by omega,hn,hd⟩
    · rename_i he
      rw [List.mem_cons,ih]
      constructor
      · rintro (h|⟨x,h,h',hn,hd⟩)
        · exact ⟨a+t,by omega,by omega,he,h.symm⟩
        · exact ⟨x,h,by omega,hn,hd⟩
      · rintro ⟨x,h,h',hn,hd⟩
        by_cases hx : x < a+t
        · exact Or.inr ⟨x,h,hx,hn,hd⟩
        · rw [show x = a+t by omega] at hd
          exact Or.inl hd.symm

theorem floor_step (x : Int) {m : Nat} (hm : 0 < m) :
    x / (m : Int) = (x-1) / (m : Int) + bit (decide (m ∣ x.natAbs)) := by
  have hp : 0 < (m : Int) := by omega
  have hn : (m : Int) ≠ 0 := by omega
  have he : m ∣ x.natAbs ↔ x % (m : Int) = 0 :=
    Int.ofNat_dvd.symm.trans (Int.dvd_natAbs.trans Int.dvd_iff_emod_eq_zero)
  have h1 := Int.emod_nonneg x hn
  have h2 := Int.emod_lt_of_pos x hp
  have h3 : x-1 = (x%(m : Int)-1) + x/(m : Int)*(m : Int) := by
    have hh := Int.emod_add_mul_ediv x m
    rw [Int.mul_comm (m : Int)] at hh; omega
  rw [h3,Int.add_mul_ediv_right _ _ hn]
  by_cases hd : m ∣ x.natAbs
  · have hz := he.mp hd
    have ht : (-1 : Int)/m = -1 := by
      have hl := (Int.ediv_lt_iff_lt_mul (a := -1) (b := 0) hp).mpr (by simp)
      have hu := Int.ediv_le_ediv hp (show -(m : Int) ≤ -1 by omega)
      rw [Int.ediv_eq_of_eq_mul_left hn (show -(m : Int) = -1 * m by simp)] at hu
      omega
    rw [hz,Int.zero_sub,ht,decide_eq_true hd,show bit true = 1 from rfl]; omega
  · have hz := mt he.mpr hd
    have ht : (x%(m : Int)-1)/(m : Int) = 0 := by
      have hl := (Int.ediv_lt_iff_lt_mul (a := x%m-1) (b := 1) hp).mpr (by simp; omega)
      have hu := Int.ediv_le_ediv hp (show 0 ≤ x%(m : Int)-1 by omega)
      rw [Int.zero_ediv] at hu; omega
    rw [ht,decide_eq_false hd,show bit false = 0 from rfl]; omega

theorem floors (a : Int) (t : Nat) {m : Nat} (hm : 0 < m) :
    (a+t-1)/(m : Int) - (a-1)/(m : Int) =
      hits m (values a t) + (zero ⟨a,t⟩ : Int) := by
  induction t with
  | zero =>
    have hh : zero ⟨a,0⟩ = 0 := by simp [zero,hi,bit]; omega
    simp [hh,values,hits]
  | succ t ih =>
    rw [show a+↑(t+1)-1 = a+t by omega,floor_step (a+t) hm,values]
    split
    · rename_i he
      have hz : zero ⟨a,t⟩ = 0 := by simp [zero,bit,hi]; omega
      have hz' : zero ⟨a,t+1⟩ = 1 := bit_eq (decide_eq_true (by dsimp only [hi]; omega))
      have hd : bit (decide (m ∣ (a+t).natAbs)) = 1 := by simp [he,bit]
      omega
    · rename_i he
      have hz : zero ⟨a,t⟩ = zero ⟨a,t+1⟩ := by
        unfold zero hi; dsimp only; congr 2; apply propext; omega
      rw [hits]; omega

theorem score (g : Interval) {m : Nat} (hm : 0 < m) :
    floorCount g m = hits m g.ds + g.zero := by
  cases g with
  | mk a t =>
    have he := floors a t hm
    dsimp only [floorCount,hi,ds]; omega

end Interval
end RangeMode.Run
