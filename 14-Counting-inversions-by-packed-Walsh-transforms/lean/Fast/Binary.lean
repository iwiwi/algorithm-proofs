module

public import Fast.Fields
public import Fast.CBest

@[expose] public section
namespace Fast.Tab
open Mat

variable {h p i j : ℕ}

def bit (x i : ℕ) := get 1 x i

theorem bit_le (x i : ℕ) : bit x i < 2 := get_lt 1 x i

theorem bit_bool (x i : ℕ) : x.testBit i = decide (bit x i = 1) := by
  simp [bit,get,Nat.testBit_eq_decide_div_mod_eq]

theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = (bit x i + bit y i)%2 := by
  have h := Nat.testBit_xor x y i
  rw [bit_bool,bit_bool,bit_bool] at h
  have e (z : ℕ) : bit z i=0 ∨ bit z i=1 := by have := bit_le z i; omega
  rcases e x with hx | hx <;> rcases e y with hy | hy <;>
    rcases e (x ^^^ y) with he | he <;> simp [hx,hy,he] at *

def bits (i : Fin (2^h)) : Bits (Fin h) := fun t => (bit i.val t.val : Bit)

noncomputable def binary (h : ℕ) : Fin (2^h) ≃ Bits (Fin h) := by
  apply Equiv.ofBijective bits
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Bits,ZMod.card]⟩
  intro i j e
  apply Fin.ext
  have hi : i.val < 2^(h*1) := by simp
  have hj : j.val < 2^(h*1) := by simp
  apply word_eq hi hj
  intro t
  have eh := congrArg ZMod.val (congrFun e t)
  simp only [bits,ZMod.val_natCast,Nat.mod_eq_of_lt (show bit i.val t.val < 2 from bit_le _ _),
    Nat.mod_eq_of_lt (show bit j.val t.val < 2 from bit_le _ _)] at eh
  exact eh

def perm (i j : Fin (2^h)) : Fin (2^h) :=
  ⟨i.val ^^^ j.val,Nat.xor_lt_two_pow i.isLt j.isLt⟩

theorem perm_comm (i j : Fin (2^h)) : perm i j = perm j i :=
  Fin.ext (Nat.xor_comm _ _)

theorem perm_twice (i j : Fin (2^h)) : perm i (perm i j) = j := by
  apply Fin.ext
  simp [perm,← Nat.xor_assoc]

theorem perm_add (i j : Fin (2^h)) :
    binary h (perm i j) = binary h i + binary h j := by
  funext k
  change (bit (i.val ^^^ j.val) k.val : Bit) = (bit i.val k.val:Bit) + (bit j.val k.val:Bit)
  rw [bit_xor,ZMod.natCast_mod,Nat.cast_add]

def parity (h i j : ℕ) := (∑ k : Fin h, bit i k.val * bit j k.val)%2

def sign (h p i j : ℕ) := 1 + (p-2)*parity h i j

theorem sign_lt (hp : 2 ≤ p) (h i j : ℕ) : sign h p i j < p := by
  have e : parity h i j ≤ 1 := by unfold parity; omega
  unfold sign
  have := Nat.mul_le_mul_left (p-2) e
  omega

theorem sign_eq [Fact p.Prime] (i j : Fin (2^h)) :
    (sign h p i.val j.val : ZMod p) = chi (ZMod p) (dot (binary h i) (binary h j)) := by
  have e : dot (binary h i) (binary h j) = (parity h i.val j.val:Bit) := by
    rw [parity,ZMod.natCast_mod,Nat.cast_sum]
    apply Fintype.sum_congr
    intro k
    exact (Nat.cast_mul _ _).symm
  rw [e,sign]
  have he : parity h i.val j.val < 2 := Nat.mod_lt _ (by decide)
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases (show parity h i.val j.val = 0 ∨ parity h i.val j.val = 1 by omega) with ha|ha
  · simp [ha]
  rw [ha,mul_one,show 1+(p-2) = p-1 by omega,Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self]
  simp

def raw (F : Type) [Field F] (h : ℕ) : Mat F (Fin (2^h)) (Fin (2^h)) :=
  fun i j => chi F (dot (bits i) (bits j))

theorem raw_rate [Fact p.Prime] (hp : 2^h < p) {z : ℕ} (hz : h ≤ 2^(2*z)) :
    Rate (raw (ZMod p) h) (min (3*h) (Cascade.best z)) := by
  have hf : Large (ZMod p) h := by
    intro i j hi hj e
    have hh : h < p := Nat.lt_two_pow_self.trans hp
    have he := congrArg ZMod.val e
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hi.trans_lt hh),
      Nat.mod_eq_of_lt (hj.trans_lt hh)] at he
  have hr : Rate (walsh (ZMod p) (Fin h)) (min (3*h) (Cascade.best z)) := by
    by_cases e : 3*h ≤ Cascade.best z
    · rw [min_eq_left e]; simpa [Nat.mul_comm] using naive (ZMod p) (Fin h)
    rw [min_eq_right (le_of_not_ge e)]
    exact Cascade.best_rate hz hf
  exact hr.eq (binary h) (fun _ _ => rfl)

theorem raw_shift [Fact p.Prime] (hp : 2 < p) (d : Fin (2^h)) (x : Fin (2^h) → ZMod p)
    (i : Fin (2^h)) :
    act (raw (ZMod p) h) (fun j => (sign h p d.val j.val : ZMod p) *
      act (raw (ZMod p) h) x j) i = (↑(2^h:ℕ):ZMod p) * x (perm i d) := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have e : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun k => (Nat.le_of_dvd (by decide) k).not_gt hp
    simpa using e
  have e : raw (ZMod p) h = re (walsh (ZMod p) (Fin h)) (binary h) (binary h) := rfl
  simp only [e,act_re,sign_eq,Equiv.apply_symm_apply]
  rw [shifted h2,← perm_add,Fintype.card_fun,ZMod.card,Fintype.card_fin,Equiv.symm_apply_apply]

end Fast.Tab
