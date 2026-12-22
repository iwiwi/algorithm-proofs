module
public import Reach.WordPair

@[expose] public section

/-! Unpacking pair operands and comparison triples in a bounded register window. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

def getR (a b : Nat) := inc b a ;; Block.load b b
def unpackPair (a b : Nat) := Block.load b a ;; getR a a
def unpack (a : Nat) := unpackPair a (a+1) ;; unpackPair a (a+2)

theorem left_action (g : Good w s lo M) (l : first ≤ a) (h : a ≤ b) (k : b < lo)
    (t : Stored lo M (M a) (.pair x y)) :
    ∃ N, Act w s lo a (.load b a) M N 1 ∧ N ptr=M ptr ∧
      Stored lo N (N b) x ∧ (a < b → Stored lo N (N a) (.pair x y)) := by
  obtain ⟨_,p,r,_⟩ := t.openPair
  have u := g.room
  have q := act_load g l h k (Nat.lt_of_le_of_lt h k) (by omega : M a < s)
  refine ⟨_,q,move_ptr (Nat.le_trans l h) _ _,?_,?_⟩
  · rw [put_eq]; exact q.old r
  intro e
  rw [put_ne (Nat.ne_of_gt e)]
  exact q.old t

theorem right_action (g : Good w s lo M) (l : first ≤ a) (h : a ≤ b) (k : b < lo)
    (t : Stored lo M (M a) (.pair x y)) :
    ∃ N, Act w s lo a (getR a b) M N 2 ∧ N ptr=M ptr ∧ Stored lo N (N b) y ∧
      (∀ j, j ≠ b → N j=M j) := by
  obtain ⟨e,p,_,r⟩ := t.openPair
  have m := Nat.le_trans l h
  have u := Nat.lt_trans p g.room
  have s₀ := act_reg g l h k (g.inc k (Nat.lt_of_le_of_lt h k) u)
  let U := put M b (M a+1)
  have b₀ : U b = M a+1 := put_eq ..
  have z : Act w s lo a (.load b b) U (put U b (U (U b))) 1 :=
    act_load s₀.ok l h k k (b₀.symm ▸ u : U b < s)
  refine ⟨_,s₀.chain z,(move_ptr m _ _).trans (move_ptr m _ _),?_,?_⟩
  · rw [put_eq U b (U (U b))]
    have eq : U (U b) = M (M a+1) := by
      rw [b₀]; exact put_ne (by omega) _ _
    exact (congrArg (fun j => Stored lo (put U b (U (U b))) j y) eq).mpr ((s₀.chain z).old r)
  intro j n
  unfold U; rw [put_ne (Ne.symm n),put_ne (Ne.symm n)]

theorem split_action (g : Good w s lo M) (l : first ≤ a) (h : a < b) (k : b < lo)
    (t : Stored lo M (M a) (.pair x y)) :
    ∃ N, Act w s lo a (unpackPair a b) M N 3 ∧ N ptr=M ptr ∧
      Stored lo N (N b) x ∧ Stored lo N (N a) y ∧ (∀ j, j ≠ a → j ≠ b → N j=M j) := by
  obtain ⟨U,v,q,b₁,w⟩ := left_action g l (Nat.le_of_lt h) k t
  obtain ⟨N,z,u,y₁,p⟩ := right_action v.ok l (Nat.le_refl _) (Nat.lt_trans h k) (w h)
  refine ⟨N,v.chain z,u.trans q,by rw [p _ (Nat.ne_of_gt h)]; exact z.old b₁,y₁,?_⟩
  intro j e r
  rw [p _ e]
  obtain ⟨_,s,_⟩ := v.budget
  cases s
  exact put_ne (Ne.symm r) _ _

theorem test_action (g : Good w s lo M) (l : first ≤ a) (k : a+2 < lo)
    (t : Stored lo M (M a) (test b c x)) :
    ∃ N, Act w s lo a (unpack a) M N 6 ∧ N ptr=M ptr ∧
      N (a+1)=b ∧ N (a+2)=c ∧ Stored lo N (N a) x := by
  obtain ⟨U,v,q,b₁,w,_⟩ := split_action g l (by omega : a < a+1) (by omega) t
  obtain ⟨N,z,u,y₁,p,f⟩ := split_action v.ok l (by omega) k w
  exact ⟨N,v.chain z,u.trans q,(f (a+1) (by omega) (by omega)).trans b₁.value,y₁.value,p⟩

end Reach.Word
