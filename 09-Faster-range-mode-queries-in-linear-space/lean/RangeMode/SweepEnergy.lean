module

public import RangeMode.ThinnerResult
public import RangeMode.DuoTriangle

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

theorem count_square (n : Nat) (f : Nat → Nat) :
    (total n f)^2 ≤ n * total n (fun i => (f i)^2) := by
  have hh := Patch.square_le (q := n) (fun i _ j _ => (Patch.square_gap (f i) (f j)).1)
  rw [Patch.square_add] at hh
  have ha : Patch.square n (fun i j => 2 * f i * f j) = 2*(total n f)^2 := by
    simp only [Patch.square,total_scale,Nat.pow_two]
    simp only [Nat.mul_comm _ (total n f),total_scale]
    grind
  have hb : Patch.square n (fun i _ => f i ^ 2) = n * total n (fun i => f i ^ 2) := by
    simp only [Patch.square,total_const,total_scale]
  rw [ha,hb,Patch.square,total_const] at hh
  omega

/-- A column eliminates all smaller and tied entries. -/
def takes (S : Mask) (v : Nat → Int) (h b : Nat) :=
  S h && S b && decide (v h ≤ v b)

theorem count_order (n : Nat) (S : Mask) (v : Nat → Int) :
    (weight n S)^2 ≤ 2 * Patch.square n (fun h b => bit (takes S v h b)) := by
  let A := fun h b => bit (takes S v h b)
  have he : ∀ h < n, ∀ b < n, bit (S h)*bit (S b) ≤ A h b + A b h := by
    intro h _ b _
    unfold A takes bit
    cases S h <;> cases S b <;> simp <;> split <;> split <;> omega
  have hh := Patch.square_le he
  have ha : Patch.square n (fun h b => A b h) = Patch.square n A := (total_flip n n A).symm
  rw [Patch.square_add,ha,← Nat.two_mul] at hh
  apply Nat.le_trans _ hh
  simp only [Patch.square,total_scale,weight,Nat.pow_two]
  simp only [Nat.mul_comm _ (total n _),total_scale]
  exact Nat.le_refl _

abbrev MatrixB := Nat → Mask
abbrev Val := Nat → Nat → Int

def sumMask (G d : Nat) (x : MatrixB) := total G (fun h => weight d (x h))

def gain (G d : Nat) (x : MatrixB) (v : Val) (b : Nat) :=
  total G (fun h => weight d (fun k => takes (fun j => x j k) (fun j => v j k) h b))

theorem gain_sum (G d : Nat) (x : MatrixB) (v : Val) :
    (sumMask G d x)^2 ≤ 2*d*total G (gain G d x v) := by
  have hh := total_le (n := d) fun k _ =>
    count_order G (fun j => x j k) (fun j => v j k)
  rw [total_scale,← Patch.square_flip] at hh
  rw [sumMask]
  unfold weight
  rw [total_flip]
  apply Nat.le_trans (count_square _ _)
  apply Nat.le_trans (Nat.mul_le_mul_left d hh)
  rw [Nat.mul_comm 2 d,Nat.mul_assoc]
  apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
  exact Nat.le_of_eq (total_flip G G (fun h b =>
    weight d (fun k => takes (fun j => x j k) (fun j => v j k) h b)))

end RangeMode.Sweep
