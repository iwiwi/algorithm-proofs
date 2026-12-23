module

public import Convolution.Join.Prefix
public import Convolution.Cover.Ranks
public import Convolution.Rate.Plan

@[expose] public section
set_option autoImplicit false

/-! Weight the donor and the receiver union separately. There are
three local choices off the displacement and two on it. -/

namespace MSSC

def keepLeft (i j : Nat) (a : Pair) :=
  decide (pop a.2 = i+j) && decide (pop a.1 = i)
def shortlist (D : Mask) (i j : Nat) := (allLeft D).filter (keepLeft i j)

def rightMass (D : Mask) := 2^(D.length-pop D)*3^pop D
def mark (v u : Nat) (a : Mask) := v^pop a * u^(a.length-pop a)
def tilt (j : Bias) (a : Pair) := mark j.U 1000000 a.1 * mark 1000000 j.V a.2

theorem mark_true (v u : Nat) (a : Mask) : mark v u (true::a) = v * mark v u a := by
  rw [mark,mark,pop_t,List.length_cons,Nat.add_sub_add_right,Nat.pow_succ']
  ac_rfl

theorem mark_false (v u : Nat) (a : Mask) : mark v u (false::a) = u * mark v u a := by
  have := pop_le a
  rw [mark,mark,pop_f,List.length_cons,
    show a.length+1-pop a = a.length-pop a+1 by omega,Nat.pow_succ']
  ac_rfl

theorem tilted_total (j : Bias) (D : Mask) : mass (allLeft D) (tilt j) = j.leftFactors.volume D := by
  apply Int.natCast_inj.mp
  rw [mass_as_total]
  induction D with
  | nil => simp [allLeft,cube,draws,diff,splits,rowLeft,cup,tilt,mark,Factors.volume]
  | cons x D ih =>
    have h (u v : Bool) (a : Pair) :
        (tilt j (color u v a) : Int) =
          (((if u then j.U else 1000000 : Nat) * (if v then 1000000 else j.V)) : Nat) *
          (tilt j a:Int) := by
      cases u <;> cases v <;> simp [tilt,color,mark_false,mark_true] <;> ac_rfl
    have he := pop_le D
    cases x
    · rw [left_f]
      simp only [h,total_add,total_mul_left,ih]
      simp only [← Nat.add_mul,← Int.natCast_add,← Int.natCast_mul]
      apply congrArg Int.ofNat
      rw [Factors.volume,Factors.volume,List.length_cons,pop_f,
        show D.length+1-pop D = D.length-pop D+1 by omega,Nat.pow_succ',Nat.mul_assoc]
      simp only [Factors.off,Bias.leftFactors,Bool.false_eq_true,↓reduceIte,Nat.add_mul]
      exact Nat.add_comm _ _
    · rw [left_t]
      simp only [h,total_add,total_mul_left,ih]
      simp only [← Nat.add_mul,← Int.natCast_add,← Int.natCast_mul]
      apply congrArg Int.ofNat
      rw [Factors.volume,Factors.volume,List.length_cons,pop_t,Nat.add_sub_add_right,
        Nat.pow_succ',Nat.mul_left_comm]
      <;> first | rfl | (simp only [Factors.on,Bias.leftFactors]; ac_rfl)

theorem right_count (D : Mask) : (allRight D).length = rightMass D := by
  suffices e : total (allRight D) (fun _ => 1) = (rightMass D : Int) by
    rw [total_const,Int.mul_one] at e
    exact Int.natCast_inj.mp e
  induction D with
  | nil => decide +kernel
  | cons x D ih =>
    have he := pop_le D
    cases x
    · rw [right_f,total_add,ih,rightMass,rightMass,List.length_cons,pop_f,
        show D.length+1-pop D = D.length-pop D+1 by omega,Nat.pow_succ',Nat.mul_assoc]
      omega
    · rw [right_t,total_add,total_add,ih,rightMass,rightMass,List.length_cons,pop_t,
        Nat.add_sub_add_right,Nat.pow_succ',Nat.mul_left_comm]
      omega

theorem left_lengths {D : Mask} {p : Pair} (h : p ∈ allLeft D) :
    p.1.length = D.length ∧ p.2.length = D.length := by
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  simp only [rowLeft,cup_length,diff_length,(cut_of_mem hv).len.1,mem_cube.mp hz,
    Nat.min_self, and_self]

theorem right_lengths {D : Mask} {p : Pair} (h : p ∈ allRight D) :
    p.1.length = D.length ∧ p.2.length = D.length := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  simp only [rowRight,(cut_of_mem hv).len.1,diff_length,mem_cube.mp hb,Nat.min_self,and_self]

theorem shortlist_bound (t : SplitPlan) {D : Mask} (hd : D.length = t.m) :
    (shortlist D t.A t.B).length * t.bias.leftFactors.weight t.A t.B t.C ≤ t.bias.leftFactors.volume D := by
  rw [shortlist,← mass_const,mass_filter,← tilted_total]
  apply mass_le
  intro a ha
  split
  · rename_i h
    simp only [keepLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hu,hv⟩ := left_lengths ha
    rw [tilt,mark,mark,h.1,h.2,hu,hv,hd,
      show t.m-t.A=t.B+t.C by have := t.pre; omega,
      show t.m-(t.A+t.B)=t.C by have := t.pre; omega]
    simp only [Bias.leftFactors,Factors.weight,Nat.mul_pow,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.zero_le _

theorem Factors.volume_sum (v : Factors) (m : Nat) :
    mass (cube m) v.volume = v.gross^m := by
  rw [Factors.gross,← cube_weight]
  exact mass_congr fun D hd => by unfold Factors.volume; rw [mem_cube.mp hd]

theorem right_cube (m : Nat) : mass (cube m) rightMass = 5^m := by
  rw [show 5=2+3 by decide,← cube_weight]
  exact mass_congr fun D hd => by unfold rightMass; rw [mem_cube.mp hd]

theorem left_count_le (D : Mask) :
    (allLeft D).length ≤ 3^D.length := by
  suffices h : total (allLeft D) (fun _ => 1) ≤ ((3^D.length : Nat) : Int) by
    rw [total_const,Int.mul_one] at h
    omega
  induction D with
  | nil => decide +kernel
  | cons x D ih =>
    rw [List.length_cons,Nat.pow_succ]
    cases x
    · rw [left_f,total_add,total_add]; omega
    · rw [left_t,total_add]; omega

end MSSC
