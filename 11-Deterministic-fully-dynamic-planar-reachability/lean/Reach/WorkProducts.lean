module
public import Reach.RailCharges

@[expose] public section

/-! Uniform multiplication by a parameter with an explicit base-case cost. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem Soft.product (h : Soft Γ a b) (z : I → Nat) :
    Soft Γ (fun i => z i * a i) (fun i => z i*(b i+1)) := by
  obtain ⟨d,q⟩ := h
  refine ⟨d,fun i => Nat.le_trans (Nat.mul_le_mul_left _ (q i)) ?_⟩
  rw [bill,bill,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem Soft.both {x y : I → Nat} (h : Soft Γ a b) (q : Soft Γ x y) :
    Soft Γ (fun i => a i * x i) (fun i => (b i+1)*(y i+1)) := by
  obtain ⟨d,t⟩ := h
  obtain ⟨e,v⟩ := q
  refine ⟨d+e,fun i => Nat.le_trans (Nat.mul_le_mul (t i) (v i)) ?_⟩
  rw [bill,bill,bill,factor,factor,factor,Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end Reach.Alg
