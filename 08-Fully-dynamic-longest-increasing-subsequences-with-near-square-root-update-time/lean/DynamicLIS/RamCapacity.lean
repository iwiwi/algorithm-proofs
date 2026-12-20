module

public import DynamicLIS.RamReserve

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

theorem CPU.ret_mem (s : CPU K) : s.returned.mem=s.mem := by
  rcases s with ⟨B,l,c⟩
  cases c <;> rfl

theorem Reserved.next (h : Reserved lo hi s) (hp : (tick s).view.space≤hi) :
    Reserved lo hi (tick s) := by
  cases s with
  | choose n b xs P Q =>
    rw [tick]
    split <;> exact h
  | load b xs R Q =>
    obtain ⟨h₁,h₂⟩ := h
    cases xs <;> rw [tick] at hp ⊢ <;>
      simp only [Stage.view,Phase.space,CPU.view,State.space,Bank.view,Bank.launch,
        Buffer.view,Bank.cons,(Buffer.writes _ _ _).1] at hp <;>
      exact ⟨h₁.push (by omega),h₂⟩
  | beginEdit D ed =>
    rw [tick] at hp ⊢
    simp only [Stage.view,Phase.space,CPU.view,State.space,Bank.launch,
      Buffer.view,(Bank.edit_size _ _).1] at hp
    exact ⟨h.2.edit (by omega),h.1⟩
  | run mode s =>
    obtain ⟨h₁,h₂⟩ := h
    rw [tick] at hp ⊢
    split
    · rename_i hdone
      rw [ite_eq_left hdone] at hp
      exact Band.finish (by rw [CPU.ret_mem];exact h₁) h₂ hp
    · rename_i hnot
      rw [ite_eq_right hnot] at hp
      simp only [Stage.view,Phase.space,CPU.view,State.space,Buffer.view] at hp
      exact ⟨h₁.advance (by omega),h₂⟩
  | transfer R S last b src acc =>
    obtain ⟨h₁,h₂⟩ := h
    cases src with
    | ptr i =>
      rw [tick] at hp ⊢
      simp only [Stage.view,Phase.space,Bank.view,Buffer.view,(Buffer.writes _ _ _).1] at hp
      exact ⟨h₁,h₂.push (by omega)⟩
    | num | key =>
      simp only [tick,Stage.view,Phase.space,CPU.view,State.space,Bank.launch,
        Buffer.view,(Bank.packet_size _ _ _ _).1] at hp
      exact ⟨h₂.packet (by omega),h₁⟩
  | done => exact h

theorem Reserved.after (h : Reserved lo hi s)
    (hp : ∀ i,i≤t → (RAM.after s i).view.space≤hi) (hi' : i≤t) :
    Reserved lo hi (RAM.after s i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hb := hp _ hi'
    rw [after_add] at hb ⊢
    exact (ih (by omega)).next hb

theorem start_room (hc : lo≤m) (hd : m≤hi) :
    Reserved lo hi (start n m ws) := by
  simp [start,Reserved,Band,Blank.allocate,Buffer.zero,hc,hd]

end DynamicLIS.Square.RAM
