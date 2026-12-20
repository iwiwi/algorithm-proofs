module

public import DynamicLIS.Edit

@[expose] public section

/-! Initial packing. Blank slots are real blocks and can receive an edit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

theorem next_mass {b i n : Nat} (hi : i < b) (hh : n ≤ (b-i)*b+1) :
    n - 2*b ≤ (b-(i+1))*b := by
  have he : b-i = b-(i+1)+1 := by omega
  rw [he,Nat.add_mul,Nat.one_mul] at hh
  omega

def pack (h b : Nat) : Nat → List α → List α → Paid (List (Block α))
  | 0,_,_ => .unit []
  | j+1,t,w =>
    let c := makeBlock h t (w.take b)
    let r := pack h b j c.val.out (w.drop b)
    ⟨c.val::r.val, c.work + r.work + b + 1⟩

def packRate (h b : Nat) := blockRate h * (b+1) + b + 1

structure PackSpec (h b k : Nat) (t w : List α) (r : Paid (List (Block α))) : Prop where
  linked : Linked h t r.val
  text : word r.val = w
  small : Small b r.val
  count : r.val.length = k
  work : r.work ≤ packRate h b * k + 1

theorem pack_spec {h b k : Nat} {w : List α} (hb : b < 2^h)
    (hw : w.length ≤ k*b) (t : List α) : PackSpec h b k t w (pack h b k t w) := by
  induction k generalizing t w with
  | zero =>
    have : w = [] := by simpa using hw
    subst w
    exact ⟨.nil,rfl,Small.nil _,rfl,by simp [pack,Paid.unit]⟩
  | succ k ih =>
    have h₁ := List.length_take_le b w
    have h₂ := Nat.lt_of_le_of_lt h₁ hb
    have he : (w.drop b).length ≤ k*b := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hw
      omega
    have hr := ih he (makeBlock h t (w.take b)).val.out
    rw [pack]
    constructor
    · exact .cons (makeBlock_ok _ h₂) hr.linked
    · dsimp only
      rw [word_cons,hr.text,makeBlock_word,List.take_append_drop]
    · exact hr.small.cons h₁
    · exact congrArg Nat.succ hr.count
    · have h₃ := makeBlock_work t h₂
      have h₄ := Nat.mul_le_mul_left (blockRate h) (Nat.add_le_add_right h₁ 1)
      have h₅ := hr.work
      dsimp only
      rw [Nat.mul_succ]
      unfold packRate at *
      omega

end DynamicLIS
