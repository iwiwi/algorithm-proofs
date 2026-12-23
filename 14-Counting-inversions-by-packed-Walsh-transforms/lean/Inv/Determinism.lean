module

public import Inv.Machine
public import Inv.Split

@[expose] public section
namespace Inv.RAM

/-- Arithmetic interpretation, used only to identify the result of a checked expression. -/
def value (r : Tape) (m : Heap) : E → Nat
  | .lit k => k
  | .reg i => r i
  | .read b a => m b (value r m a)
  | .bin op x y => Op.act (value r m x) (value r m y) op

variable {w s : Nat} {r : Tape} {m u : Heap} {e : E} {x : Nat}

theorem Eval.result (h : Eval w s r m e x) : value r m e = x := by
  induction h with
  | lit | reg => rfl
  | read _ _ _ ih => simp only [value, ih]
  | bin _ _ _ _ ih ig => simp only [value, ih, ig]

theorem Eval.word (h : Eval w s r m e x) : x < 2^w := by cases h <;> assumption

/-- Executing a list of loop iterations. This interpreter also counts the steps. -/
def iterate (f : Nat → Heap → Heap × Nat) (m : Heap) : Nat → Heap × Nat
  | 0 => (m, 0)
  | k+1 =>
    let a := iterate f m k
    let b := f k a.1
    (b.1, a.2 + b.2)

def execute : Code → Tape → Heap → Heap × Nat
  | .skip, _, m => (m, 1)
  | .store b a v, r, m => (wr m b (value r m a) (value r m v), a.cost + v.cost + 1)
  | .seq p q, r, m =>
    let a := execute p r m
    let b := execute q r a.1
    (b.1, a.2 + b.2 + 1)
  | .bind i x p, r, m =>
    let a := execute p (put r i (value r m x)) m
    (a.1, x.cost + a.2 + 1)
  | .branch x p q, r, m =>
    let a := if 0 < value r m x then execute p r m else execute q r m
    (a.1, x.cost + a.2 + 1)
  | .repeat i n p, r, m =>
    let k := value r m n
    let a := iterate (fun j => execute p (put r i j)) m k
    (a.1, n.cost + 2 + 2*k + a.2)

theorem iterate_bound (f : Nat → Heap → Heap × Nat) (ms : Nat → Heap) (ts : Nat → Nat)
    (m : Heap) (k : Nat) (h0 : ms 0 = m)
    (h : ∀ j, j < k → (f j (ms j)).1 = ms (j+1) ∧ (f j (ms j)).2 ≤ ts j) :
    (iterate f m k).1 = ms k ∧ (iterate f m k).2 ≤ total k ts := by
  induction k with
  | zero => simp [iterate, h0]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨c,d⟩ := h k (by omega)
    simp only [iterate, a, c, total_succ, true_and]
    exact Nat.add_le_add b d

/-- Trace witnesses do not choose the answer or allow undercharging any operation. -/
theorem Run.sound {p : Code} {t : Nat} (h : Run w s p r m u t) :
    (execute p r m).1 = u ∧ (execute p r m).2 ≤ t := by
  induction h with
  | skip => exact ⟨rfl, Nat.le_refl _⟩
  | store ha _ hv => simp only [execute, ha.result, hv.result, Nat.le_refl, and_self]
  | seq _ _ h1 h2 =>
    simp only [execute, h1.1, h2.1, true_and]
    exact Nat.add_le_add_right (Nat.add_le_add h1.2 h2.2) 1
  | bind he _ ih =>
    simp only [execute, he.result, ih.1, true_and]
    exact Nat.add_le_add_right (Nat.add_le_add_left ih.2 _) 1
  | yes he hk _ ih =>
    simp only [execute, he.result, ite_eq_left hk, ih.1, true_and]
    exact Nat.add_le_add_right (Nat.add_le_add_left ih.2 _) 1
  | no he _ ih =>
    simp only [execute, he.result, Nat.lt_irrefl, ite_false, ih.1, true_and]
    exact Nat.add_le_add_right (Nat.add_le_add_left ih.2 _) 1
  | @«repeat» i n p r m u k ms ts he h0 hk _ ih =>
    have ha := iterate_bound (fun j => execute p (put r i j)) ms ts m k h0 ih
    simp only [execute, he.result, ha.1, hk, true_and]
    exact Nat.add_le_add_left ha.2 _
  | more _ ht ih => exact ⟨ih.1, Nat.le_trans ih.2 ht⟩

end Inv.RAM
