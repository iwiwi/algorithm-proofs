module

public import Fast.Wide

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

def address (b : Bank) (v : E) := v + E.lit (reserve b)

namespace Expansion

def expr (opE : Op → E → E → E) : E → E
  | .reg i => .reg i
  | .lit x => .lit x
  | .read b i => .read b (address b (expr opE i))
  | .bin o x y => opE o (expr opE x) (expr opE y)

/-- Static translation, independent of the word size. -/
def lower (opE : Op → E → E → E) : Code → Code
  | .skip => .skip
  | .store b i x => .store b (address b (expr opE i)) (expr opE x)
  | .seq p q => .seq (lower opE p) (lower opE q)
  | .bind i e p => .bind i (expr opE e) (lower opE p)
  | .branch e p q => .branch (expr opE e) (lower opE p) (lower opE q)
  | .repeat i n p => .repeat i (expr opE n) (lower opE p)

/-- A constant depending only on the code, covering one expansion at every node. -/
def weight (opE : Op → E → E → E) : Code → ℕ
  | .skip => 1
  | .store b i x => (address b (expr opE i)).cost + (expr opE x).cost + 1
  | .seq p q => weight opE p + weight opE q
  | .bind _ e p | .repeat _ e p => (expr opE e).cost + weight opE p
  | .branch e p q => (expr opE e).cost + weight opE p + weight opE q

theorem total_scale (k n : ℕ) (f : Tape) :
    total n (fun j => k*f j) = k*total n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ,total_succ,ih,mul_add]


/-- A single cost argument for both arithmetic translations. The relation R
includes the invariant of the generated tables. The source bank image
leaves one cell free for the bit length. -/
theorem run (opE : Op → E → E → E) {w s W S : ℕ} (R : Heap → Heap → Prop)
    (translated_cell : ∀ {i}, ∀ b : Bank, i < s → i+reserve b < S)
    (translated_address : ∀ {i r v e}, ∀ b : Bank, i < s → Eval W S r v e i →
      Eval W S r v (address b e) (i+reserve b))
    (wrote : ∀ {m v i}, R m v → i < s → ∀ b x,
      R (wr m b i x) (wr v b (i+reserve b) x))
    (expr_eval : ∀ {m v r e x}, R m v → Eval w s r m e x → Eval W S r v (expr opE e) x)
    {m u v : Heap} {r : Tape} {p : Code} {k t : ℕ}
    (hr : Run w s p r m u t) (hw : weight opE p < k) (hs : R m v) :
    ∃ z, Run W S (lower opE p) r v z (k*t) ∧ R u z := by
  have hp : 0 < k := Nat.zero_lt_of_lt hw
  induction hr generalizing v with
  | skip =>
    exact ⟨_,Run.skip.more (by omega),hs⟩
  | @store b addr val i x r m ea hi ev =>
    have ea' := translated_address b hi (expr_eval hs ea)
    refine ⟨_,(Run.store ea' (translated_cell b hi) (expr_eval hs ev)).more ?_,wrote hs hi b x⟩
    exact hw.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  | seq _ _ ih ik =>
    rw [weight] at hw
    obtain ⟨v',hv',sv'⟩ := ih (by omega) hs
    obtain ⟨z,hz,sz⟩ := ik (by omega) sv'
    exact ⟨z,(hv'.seq hz).more (by rw [mul_add,mul_add,mul_one]; omega),sz⟩
  | bind he _ ih =>
    rw [weight] at hw
    obtain ⟨z,hz,sz⟩ := ih (by omega) hs
    exact ⟨z,(Run.bind (expr_eval hs he) hz).more (by rw [mul_add,mul_add,mul_one]; omega),sz⟩
  | yes he ht _ ih =>
    rw [weight] at hw
    obtain ⟨z,hz,sz⟩ := ih (by omega) hs
    exact ⟨z,(Run.yes (expr_eval hs he) ht hz).more (by rw [mul_add,mul_add,mul_one]; omega),sz⟩
  | no he _ ih =>
    rw [weight] at hw
    obtain ⟨z,hz,sz⟩ := ih (by omega) hs
    exact ⟨z,(Run.no (expr_eval hs he) hz).more (by rw [mul_add,mul_add,mul_one]; omega),sz⟩
  | @«repeat» i n p r m u l ms ts he h0 hl _ ih =>
    rw [weight] at hw
    have start : R (ms 0) v := h0.symm ▸ hs
    have step : ∀ j, j < l → ∀ v', R (ms j) v' → ∃ z,
        Run W S (lower opE p) (put r i j) v' z (k*ts j) ∧ R (ms (j+1)) z :=
      fun j hj _ hv => ih j hj (by omega) hv
    rw [← hl]
    refine Run.loopVary (fun j => R (ms j)) (fun j => k*ts j) (expr_eval hs he)
      start step ?_
    change _ ≤ k*(n.cost+2+2*l+total l ts)
    rw [total_scale,mul_add k,mul_add k,mul_add k]
    have := Nat.le_mul_of_pos_left (2*l) hp
    omega
  | more _ h ih =>
    obtain ⟨z,hz,sz⟩ := ih hw hs
    exact ⟨z,hz.more (Nat.mul_le_mul_left _ h),sz⟩

end Expansion
end Fast.Arith
