module

public import RangeMode.MachineCompile

@[expose] public section

namespace RangeMode.Machine
open RAM

def Cmd.program (c : Cmd) : Program := c.code 0 ++ [.halt]

def input (xs : List Nat) := (init xs (fun _ => 0)).reg

theorem init_valid {xs m w} (h : ∀ x ∈ xs, x < 2^w) (hm : Small w m) :
    Valid w (init xs m) := by
  refine ⟨?_,hm⟩
  intro j
  dsimp only [init]
  cases hj : xs[j]? with
  | none => exact Nat.pow_pos (by decide)
  | some x => exact h x (List.mem_of_getElem? hj)

/-- Includes the final fetch of HALT. The trace bounds memory addresses
    at every instruction, and the result includes the exact tape. -/
theorem Exec.program {xs : List Nat} {w M c m u v t} (h : Exec M c (input xs) m u v t)
    (hw : M ≤ 2^w) (hl : xs.length ≤ 4) (hx : ∀ x ∈ xs, x < 2^w) (hm : Small w m) :
    ∃ (k : Nat) (b : State),
      Finishes c.program w (init xs m) k b ∧ Within M c.program w (init xs m) k ∧
      k ≤ t*c.cost + 1 ∧ b.reg 0 = u 0 ∧ b.mem = v ∧ Valid w b := by
  have hr := (At.here c.program)
  unfold Cmd.program at hr
  obtain ⟨a,k,pa,ea,sa,ba⟩ := h.compile hw (Same.init xs m hl) (init_valid hx hm) hr.left
  have halt := hr.right.one
  rw [Cmd.length,← show a.pc = 0+c.cost from ea] at halt
  have hk := pa.sound
  refine ⟨k+1,a,⟨by omega,hk.1,halt⟩,?_,by omega,sa.1 0,sa.2,pa.valid (init_valid hx hm)⟩
  intro i hi ins hget
  by_cases ht : i < k
  · exact hk.2 i ht ins hget
  · have he : i = k := by omega
    subst i
    unfold Cmd.program at hget ⊢
    rw [hk.1] at hget ⊢
    have : ins = .halt := Option.some.inj (hget.symm.trans halt)
    subst ins
    trivial

end RangeMode.Machine
