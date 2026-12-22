module
public import Reach.BackwardCopy

@[expose] public section

/-! Register overwrite after copying the two source values. Either operand can coincide with the destination. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def make (a b c : Nat) : Block :=
  push b ;; push c ;; .lit a 2 ;; .calc .minus a ptr a

theorem Act.kept (r : Act w s lo a f M N t) (k : i < a) (p : i ≠ ptr) (l : a ≤ M ptr) :
    N i = M i := r.frame.fixed _ (by omega) p (.inl k)

theorem Act.slab (r : Act w s lo a f M N t) (m : Good w s lo M) (l : j ≤ lo)
    (z : i < j) (q : i ≠ ptr) (x : j ≤ a) :
    N i = M i := r.frame.fixed _ (Nat.lt_of_lt_of_le z (Nat.le_trans l m.floor))
      q (.inl (Nat.lt_of_lt_of_le z x))

def dec (a b : Nat) := Block.calc .minus a b one

theorem Good.dec (g : Good w s lo M) (k : a < lo) (t : b < lo)
    (q : 0 < M b) (z : M b ≤ s) :
    Exec w s (Word.dec a b) M 1 (put M a (M b-1)) := by
  have l : one < lo := Nat.lt_of_lt_of_le (by decide : one < first) g.regs
  exact op_at w M _ _ _ _ _ (g.slot k) (g.slot t) (g.slot l)
    (by rw [g.unit]; omega) (by rw [g.unit]; rfl) (by have := g.words; omega)

theorem act_make (g : Good w s lo M) (l : first ≤ a) (r : a < lo) (u : b < lo) (v : c < lo) (nc : c ≠ ptr)
    (h : M ptr + 2 < s) (x₀ : Stored lo M (M b) x) (y₀ : Stored lo M (M c) y) :
    ∃ N, Act w s lo a (make a b c) M N 6 ∧ N ptr = M ptr + 2 ∧
      Stored lo N (N a) (.pair x y) ∧
      (∀ i, i < lo → i ≠ a → i ≠ ptr → N i = M i) := by
  let U := issue M (M b)
  have A := push_action g u (by omega) a
  have pu : U ptr = M ptr + 1 := issue_ptr ..
  have B := push_action (M:=U) A.ok v (by omega) a
  let V := issue U (U c)
  have pv : V ptr = M ptr + 2 := (issue_ptr ..).trans (by rw [pu])
  have l₂ := word_lit (s:=s) w V a 2 (g.slot r) (by have := g.words; omega)
  have C := act_reg B.ok l (Nat.le_refl _) r l₂
  let W := put V a 2
  have pw : W ptr = M ptr + 2 := (move_ptr l ..).trans pv
  have aw : W a = 2 := put_eq ..
  have z := op_at (s:=s) w W .minus a ptr a (M ptr) (g.slot r) (g.slot g.regs) (g.slot r)
    (by omega) (by rw [pw,aw]; simp [binary]) (g.bound g.room)
  have H := act_reg C.ok l (Nat.le_refl _) r z
  let N := put W a (M ptr)
  have r₀ : N ptr = M ptr + 2 := (move_ptr l ..).trans pw
  have later : ∀ i, lo ≤ i → N i = V i := by
    intro i k; unfold N W; rw [put_ne (by omega : a ≠ i),put_ne (by omega : a ≠ i)]
  have ab := A.chain (B.chain (C.chain H))
  refine ⟨N,ab,r₀,?_,?_⟩
  · have b₀ : N (M ptr) = M b := by
      rw [later _ g.floor]
      exact (issue_keep (by have := g.floor; have : ptr < lo := g.regs; omega : M ptr ≠ ptr)
        (by omega : M ptr < U ptr) _).trans (issue_at g _)
    have c₀ : N (M ptr+1) = M c := by
      rw [later _ (by have := g.floor; omega),←pu]
      rw [show V (U ptr) = U c from issue_at A.ok _]
      exact issue_keep (nc : c ≠ ptr) (by have := g.floor; omega) _
    rw [show N a = M ptr from put_eq ..]
    exact .pair g.floor (by omega) (by rw [b₀]; exact ab.old x₀) (by rw [c₀]; exact ab.old y₀)
  intro i k m n
  unfold N W
  rw [put_ne (Ne.symm m),put_ne (Ne.symm m)]
  exact (issue_keep n (by have := g.floor; omega : i < U ptr) _).trans
    (issue_keep n (by have := g.floor; omega) _)

end Reach.Word
