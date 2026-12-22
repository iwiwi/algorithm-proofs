module
public import Reach.WordHeap

@[expose] public section

/-! Composition rules for the live prefix, stack and allocation pointer. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

structure Act (w s lo a : Nat) (f : Block) (M N : Mem) (t : Nat) : Prop where
  ok : Good w s lo N
  frame : Frame lo a M N
  budget : ∃ k, Exec w s f M k N ∧ k ≤ t

variable {L : Mem}

theorem Act.chain (v : Act w s lo a f M N t) (u₀ : Act w s lo a g N Q u) :
    Act w s lo a (f ;; g) M Q (t+u) := by
  obtain ⟨j,h,l⟩ := v.budget
  obtain ⟨i,m,r⟩ := u₀.budget
  exact ⟨u₀.ok,v.frame.seq u₀.frame,_,.seq h m,Nat.add_le_add l r⟩

theorem Act.trim (v : Act w s lo b f M N t) (h : a ≤ b) :
    Act w s lo a f M N t := ⟨v.ok,v.frame.lower h,v.budget⟩

theorem Act.weaken (v : Act w s lo a f M N t) (h : t ≤ u) :
    Act w s lo a f M N u :=
  let ⟨_,g,k⟩ := v.budget
  ⟨v.ok,v.frame,_,g,Nat.le_trans k h⟩

theorem Act.keep (v : Act w s lo b f M N t) (h : first ≤ i) (k : i < b) (l : b ≤ M ptr) :
    N i = M i := v.frame.keep h k l

theorem Act.old (v : Act w s lo a f M N t) (h : Stored lo M i x) :
    Stored lo N i x := h.later v.frame v.ok.regs

theorem act_reg (g : Good w s lo M) (l : first ≤ a) (h : a ≤ i) (b : i < lo)
    (e : Exec w s f M t (put M i u)) : Act w s lo a f M (put M i u) t :=
  ⟨g.update (Nat.le_trans l h) u,changed (Nat.le_trans l h) h b M u,_,e,Nat.le_refl _⟩

theorem act_load (g : Good w s lo M) (l : first ≤ a) (h : a ≤ i) (b : i < lo)
    (u : j < lo) (v : M j < s) :
    Act w s lo a (.load i j) M (put M i (M (M j))) 1 :=
  act_reg g l h b (.load (g.slot b) (g.slot u) v)

def move (i j : Nat) := Block.calc .plus i j zero
def inc (i j : Nat) := Block.calc .plus i j one

theorem Good.copy (g : Good w s lo M) (k : i < lo) (z : j < lo) (v : M j < 2^w) :
    Exec w s (move i j) M 1 (put M i (M j)) := by
  have a : zero < lo := Nat.lt_of_lt_of_le (show zero < first by decide) g.regs
  have h := Exec.calc (w:=w) (M:=M) (op:=.plus) (g.slot k) (g.slot z) (g.slot a)
  rw [g.zeroed,applyOp,Nat.add_zero,Nat.mod_eq_of_lt v] at h
  exact h

theorem Good.inc (g : Good w s lo M) (k : i < lo) (z : j < lo) (v : M j + 1 < s) :
    Exec w s (Word.inc i j) M 1 (put M i (M j + 1)) := by
  have a : one < lo := Nat.lt_of_lt_of_le (show one < first by decide) g.regs
  have h := Exec.calc (w:=w) (M:=M) (op:=.plus) (g.slot k) (g.slot z) (g.slot a)
  rw [g.unit,applyOp,Nat.mod_eq_of_lt (g.bound v)] at h
  exact h

end Reach.Word
