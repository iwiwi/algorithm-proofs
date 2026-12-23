module

public import Convolution.Join.Correction

@[expose] public section
set_option autoImplicit false

/-!
For one address count rows on which the donor and the receiver both
have the requested ranks. The two left masks occupy complementary
positions wherever the shift is visible.
-/

namespace MSSC

def sideWeight (j : Bias) (r : Pair) :=
  j.P^pop r.1 * j.T^((cup r.1 r.2).length-pop (cup r.1 r.2))

def bothWeight (j : Bias) (D : Mask) (r : Pair) :=
  sideWeight j r * sideWeight j (flip D r) * mark (j.Q*1000000^2) j.R r.2

def sideFactor (j : Bias) (x y : Bool) := if x then j.P else if y then 1 else j.T

theorem sideHead (j : Bias) (x y : Bool) (r : Pair) :
    sideWeight j (color x y r) = sideFactor j x y * sideWeight j r := by
  have h := pop_le (cup r.1 r.2)
  cases x <;> cases y <;>
    simp only [sideWeight,color,cup_cons,Bool.false_or,Bool.true_or,List.length_cons,pop_t,pop_f,
      Nat.add_sub_add_right,show (cup r.1 r.2).length+1-pop (cup r.1 r.2) =
        (cup r.1 r.2).length-pop (cup r.1 r.2)+1 by omega,Nat.pow_succ',sideFactor,
      Bool.false_eq_true,↓reduceIte,Nat.one_mul] <;> ac_rfl

def headFactor (j : Bias) (d x y : Bool) :=
  sideFactor j x y * sideFactor j (x ^^ (d && !y)) y *
    (if y then j.Q*1000000^2 else j.R)

theorem bothHead (j : Bias) (d x y : Bool) (D : Mask) (r : Pair) :
    bothWeight j (d::D) (color x y r) = headFactor j d x y * bothWeight j D r := by
  have h : flip (d::D) (color x y r) = color (x ^^ (d && !y)) y (flip D r) := rfl
  rw [bothWeight,h,sideHead,sideHead,bothWeight,headFactor]
  cases y <;> simp only [color,mark_true,mark_false,Bool.false_eq_true,↓reduceIte] <;> ac_rfl

theorem headSum (j : Bias) (d : Bool) :
    headFactor j d false false +
      (headFactor j d true false + headFactor j d false true) =
    (if d then j.moveFactors.on else j.moveFactors.off) := by
  cases d <;>
    simp [headFactor,sideFactor,Bias.moveFactors,Bias.pairFactors,
      Factors.off,Factors.on,Nat.pow_succ] <;> ac_rfl

theorem bothTotal (j : Bias) (D : Mask) :
    mass (rows D.length) (bothWeight j D) = j.moveFactors.volume D := by
  induction D with
  | nil => simp [rows,cube,draws,splits,bothWeight,sideWeight,flip,mark,Factors.volume,cup,bxor,diff]
  | cons d D ih =>
    rw [List.length_cons,mass_rows_succ]
    simp only [bothHead,mass_mul_left,← Nat.add_mul,ih,headSum]
    have h := pop_le D
    cases d
    · simp only [Bool.false_eq_true,↓reduceIte]
      rw [Factors.volume,Factors.volume,List.length_cons,pop_f,
        show D.length+1-pop D = D.length-pop D+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    · simp only [↓reduceIte]
      rw [Factors.volume,Factors.volume,List.length_cons,pop_t,Nat.add_sub_add_right,
        Nat.pow_succ',Nat.mul_left_comm]

theorem bothAt (t : SplitPlan) {D : Mask} {r : Pair} (hd : D.length=t.m) (hr : r ∈ rows t.m)
    (h : keepLeft t.A t.B (imageL D r) && broad t.B r) :
    bothWeight t.bias D r = t.bias.moveFactors.weight t.A t.B t.C := by
  simp only [keepLeft,broad,imageL,receiverUnion,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hu',ha'⟩,hb⟩ := h
  have hu := of_decide_eq_true hu'
  have ha := of_decide_eq_true ha'
  have hr' := flip_mem hd hr
  have hx := (mem_rows.mp hr).2.ranks
  have hy := (mem_rows.mp hr').2.ranks
  rw [flip_snd] at hy
  have hm := (mem_rows.mp hr').1
  rw [flip_snd] at hm
  have he : pop (flip D r).1 = t.A := by omega
  have h₁ : t.m-(t.A+t.B)=t.C := by have := t.pre; omega
  have h₂ : t.m-t.B=t.A+t.C := by have := t.pre; omega
  simp only [bothWeight,sideWeight,(mem_rows.mp hr).1,hm,mark,← hx,ha,hb,he,
    (row_lengths hr).2,← hy,flip_snd,h₁,h₂,Nat.pow_add,Bias.moveFactors,Bias.pairFactors,
    Factors.weight,Nat.mul_pow]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_pow]
  ac_rfl

end MSSC
