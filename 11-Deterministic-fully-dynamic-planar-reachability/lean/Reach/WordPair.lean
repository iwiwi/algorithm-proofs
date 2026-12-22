module
public import Reach.WordPush

@[expose] public section

/-! Pairs consume exactly two addresses. Projection is constant time, irrespective of sharing. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

def pack (a b c : Nat) := move a ptr ;; push b ;; push c

theorem pack_word (g : Good w s lo M) (l : first ≤ a) (t : a < lo)
    (m : a < b) (v : b < lo) (r : a < c) (u : c < lo)
    (h : M ptr + 2 < s) (x₁ : Stored lo M (M b) x) (y₁ : Stored lo M (M c) y) :
    ∃ N, Act w s lo a (pack a b c) M N 5 ∧ N ptr = M ptr + 2 ∧
      Stored lo N (N a) (.pair x y) := by
  let U := put M a (M ptr)
  let V := issue U (U b)
  let R := issue V (V c)
  have q : Act w s lo a (move a ptr) M U 1 :=
    act_reg g l (Nat.le_refl _) t (g.copy t g.regs (g.bound g.room))
  have e : U ptr = M ptr := move_ptr l _ _
  have j : V ptr = M ptr + 1 := (issue_ptr _ _).trans (by rw [e])
  have k : Act w s lo a (push b) U V 2 := push_action q.ok v (by rw [e]; omega) a
  have z : Act w s lo a (push c) V R 2 := push_action k.ok u (by rw [j]; omega) a
  have result := q.chain (k.chain z)
  have p : R ptr = M ptr + 2 := (issue_ptr _ _).trans (by rw [j])
  refine ⟨R,result,p,?_⟩
  have aa : ptr < a := l
  have e₀ : U a = M ptr := put_eq ..
  have s₀ : V a = M ptr := (issue_keep (Nat.ne_of_gt aa)
    (Nat.lt_of_lt_of_le t q.ok.floor) _).trans e₀
  have s₁ : R a = M ptr := (issue_keep (Nat.ne_of_gt aa)
    (Nat.lt_of_lt_of_le t k.ok.floor) _).trans s₀
  have a₁ : V (M ptr) = M b := by
    rw [←e]; exact (issue_at q.ok _).trans (put_ne (Nat.ne_of_lt m) ..)
  have a₂ : R (M ptr) = M b :=
    (issue_keep (Nat.ne_of_gt (show ptr < M ptr from Nat.le_trans g.regs g.floor))
      (by rw [j]; omega : M ptr < V ptr) _).trans a₁
  have b₁ : V c = M c :=
    (issue_keep (by omega) (Nat.lt_of_lt_of_le u q.ok.floor) _).trans
      (put_ne (Nat.ne_of_lt r) ..)
  have b₂ : R (M ptr + 1) = M c := by rw [←j]; exact (issue_at k.ok _).trans b₁
  rw [s₁]
  exact Stored.pair g.floor (by rw [p]; omega) (a₂.symm ▸ result.old x₁)
    (b₂.symm ▸ result.old y₁)

theorem Stored.openPair (h : Stored lo M i (.pair x y)) :
    lo ≤ i ∧ i+1 < M ptr ∧ Stored lo M (M i) x ∧ Stored lo M (M (i+1)) y := by
  cases h with
  | pair l r a b => exact ⟨l,r,a,b⟩

theorem Stored.value (h : Stored lo M i (.atom a)) : i = a := by cases h; rfl

end Reach.Word
