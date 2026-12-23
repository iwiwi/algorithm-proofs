module

public import Fast.WideTables
public import Fast.Sorting
public import Fast.Time

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- The overhead factor is a fixed natural number computed from the program. -/
def factorOf (p : Code) := weight p + 3

theorem larger_cost (p : Code) (a : Inv.Scale) :
    3500*a.N+(weight p+1)*(3200*a.N+Tab.budget a)+1 ≤
      factorOf p * (3200*a.N+Tab.budget a) := by
  rw [factorOf,add_mul,add_mul (weight p),one_mul]
  have := a.npos
  omega

theorem reduced_time (p : Code) (n : ℕ) :
    let a := scale n
    (3500*a.N+(weight p+1)*(3200*a.N+Tab.budget a)+1)^4*(a.K.log2+1) ≤
      (factorOf p)^4 * Tab.limit n a.K := by
  let a := scale n
  apply (Nat.mul_le_mul_right (a.K.log2+1)
    (Nat.pow_le_pow_left (larger_cost p a) 4)).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (Tab.wordTime n)

theorem cells_fit (a : Inv.Scale) : 32*cells a ≤ 2^wide a := by
  apply le_trans _ ((Fsmall a).trans (by exact (small (a:=a) le_rfl).le))
  unfold cells Inv.Scale.s
  omega

theorem width_eq (a : Inv.Scale) : wide a = 128*(a.K+1) := by unfold wide Inv.Scale.w; omega

theorem cells_eq (a : Inv.Scale) : cells a = 48*2^a.K := by
  unfold cells Inv.Scale.s Inv.Scale.N; ring

theorem reduced_run {xs : List ℕ} (a : Inv.Scale) (e : a=scale xs.length)
    (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v t, Run (wide a) (cells a) (compile Tab.onWords) (init xs.length) (start xs) v t ∧
      v 1 0=inversions xs ∧
      t^4*(a.K.log2+1) ≤ (factorOf Tab.onWords)^4 * Tab.limit xs.length a.K := by
  obtain ⟨w,hw,ew⟩ := Tab.onWords_run e hx
  obtain ⟨v,hv,ev⟩ := compile_run e hw
  refine ⟨v,_,hv,ev.trans ew,?_⟩
  subst a
  exact reduced_time Tab.onWords xs.length

end Fast.Arith
