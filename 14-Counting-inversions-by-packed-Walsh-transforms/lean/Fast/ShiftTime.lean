module

public import Fast.ShiftSimulation

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM

def restricted (p : Code) := compile (Arith.compile p)
def extra (p : Code) := weight (Arith.compile p) + 2
def overhead (p : Code) := (extra p)^4 * (Arith.factorOf p)^4

theorem program_addShift (p : Code) : (restricted p).addShift :=
  compile_addShift (Arith.compile_plain _)

theorem cost (p : Code) (a : Inv.Scale) :
    let t := 3500*a.N+(Arith.weight p+1)*(3200*a.N+Tab.budget a)+1
    350*a.N+(weight (Arith.compile p)+1)*t+1 ≤ extra p*t := by
  intro t
  rw [extra,add_mul,add_mul (weight _),one_mul]
  have : 350*a.N + 1 ≤ t := by unfold t; omega
  omega

theorem time (p : Code) (n : ℕ) :
    let a := scale n
    let t := 3500*a.N+(Arith.weight p+1)*(3200*a.N+Tab.budget a)+1
    (350*a.N+(weight (Arith.compile p)+1)*t+1)^4*(a.K.log2+1) ≤
      overhead p * Tab.limit n a.K := by
  let a := scale n
  apply (Nat.mul_le_mul_right (a.K.log2+1)
    (Nat.pow_le_pow_left (cost p a) 4)).trans
  rw [overhead,mul_pow,mul_assoc,mul_assoc ((extra p)^4) _ (Tab.limit _ _)]
  exact Nat.mul_le_mul_left _ (Arith.reduced_time p n)

theorem program_run {xs : List ℕ} (a : Inv.Scale) (e : a=scale xs.length)
    (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v t, Run (Arith.wide a) (capacity a) (restricted Tab.onWords) (init xs.length) (start xs) v t ∧
      v 1 0=inversions xs ∧
      t^4*(a.K.log2+1) ≤ overhead Tab.onWords * Tab.limit xs.length a.K := by
  obtain ⟨u,hu,eu⟩ := Tab.onWords_run e hx
  obtain ⟨v,hv,ev⟩ := Arith.compile_run e hu
  obtain ⟨z,hz,ez⟩ := compile_run e hv
  refine ⟨z,_,hz,ez.trans (ev.trans eu),?_⟩
  subst a
  exact time Tab.onWords xs.length

end Fast.Shift
