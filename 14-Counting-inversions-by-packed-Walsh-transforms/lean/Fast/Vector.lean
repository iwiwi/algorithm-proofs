module

public import Fast.Access

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {w s n d r0 c : ℕ} {r : Tape} {m : Heap} {b : Bank} {a e f : E}

structure Written {n : ℕ} (m u : Heap) (b : Bank) (d : ℕ) (x : Fin n → ℕ) : Prop where
  only : Only b m u
  atIndex : ∀ i : Fin n, u b (d+i.val) = x i
  kept : ∀ j, j<d ∨ d+n ≤ j → u b j=m b j

/-- Loop over a contiguous interval. The expression may read the prior
contents of the cell being changed and arbitrarily many unchanged banks
within its fixed expression cost. -/
theorem write_vector (x : Fin n → ℕ) (hn : Eval w s r m e n)
    (step : ∀ i : Fin n, ∀ u, Only b m u → u b (d+i.val) = m b (d+i.val) →
      Eval w s (put r r0 i.val) u a (d+i.val) ∧ d+i.val < s ∧
      Eval w s (put r r0 i.val) u f (x i))
    (time : e.cost + 2 + 2*n+n*(a.cost+f.cost+1) ≤ c) :
    ∃ u, Run w s (.repeat r0 e (.store b a f)) r m u c ∧ Written m u b d x := by
  let inv := fun k (u : Heap) => Only b m u ∧
    (∀ i : Fin n, i.val < k → u b (d+i.val) = x i) ∧
    (∀ j, j<d ∨ d+k ≤ j → u b j=m b j)
  obtain ⟨v,hv,ho,ha,hk⟩ := Run.loopState (i:=r0) (p:=.store b a f) inv (a.cost+f.cost+1)
    hn ⟨Only.same _ _,by simp,fun _ _ => rfl⟩ (fun i hi u h => by
      obtain ⟨h1,h2,h3⟩ := step ⟨i,hi⟩ u h.1 (h.2.2 _ (.inr (le_refl _)))
      refine ⟨_,.store h1 h2 h3,h.1.thenOf (Only.wrote _ _ _ _),?_,?_⟩
      · intro j hj
        by_cases he : j.val=i
        · have e : j=⟨i,hi⟩ := Fin.ext he
          subst j; simp
        rw [wr_self,put_ne (by dsimp; omega)]
        exact h.2.1 _ (by omega)
      · intro j hj
        rw [wr_self,put_ne (by dsimp; omega)]
        exact h.2.2 _ (by omega)) time
  exact ⟨v,hv,ho,fun i => ha i i.isLt,hk⟩

variable {q : Modulus} {a₀ : Inv.Scale}
  {x y : Array q.toSlice}

def stored {q : Modulus} (m : Heap) (x : Array q.toSlice) := ∀ i : Fin q.s, m 5 i.val = x i
def words {q : Modulus} (x : Array q.toSlice) := ∀ i, x i < q.U

def curr : E := .reg 40
def arg : E := .read 5 curr
def perWord (v : E) : Code := .repeat 40 (.reg 12) (.store 5 curr v)

theorem run_perWord (h : Fits a₀ q) (cfg : CircuitRegs q r) (hm : stored (q:=q) m x)
    (hx : words (q:=q) x)
    (step : ∀ i : Fin q.s, ∀ u, Only 5 m u →
      Eval a₀.w a₀.s (put r 40 i.val) u curr i.val →
      Eval a₀.w a₀.s (put r 40 i.val) u arg (x i) →
      Eval a₀.w a₀.s (put r 40 i.val) u f (y i))
    (hc : f.cost ≤ 120) :
    ∃ v, Run a₀.w a₀.s (perWord f) r m v (130*q.s) ∧ Only 5 m v ∧ stored (q:=q) v y := by
  obtain ⟨v,hv,hu⟩ := write_vector (r0:=40) (b:=5) (d:=0) (a:=curr) (f:=f) y
    (h.rows cfg) (fun i u hu he => by
      simp only [zero_add] at he ⊢
      have hl := i.isLt.trans q.s_lt
      have e : Eval a₀.w a₀.s (put r 40 i.val) u curr i.val :=
        .regEq put_eq (h.small hl.le)
      exact ⟨e,Fits.place (hl.le.trans h.up),step i u hu e
        (h.smallRead e hl (he.trans (hm i)) (hx i))⟩)
    (c:=130*q.s) (by
      have := Nat.mul_le_mul_left q.s hc
      have := q.sp
      simp only [curr,E.cost]
      rw [Nat.mul_add,Nat.mul_add]
      omega)
  exact ⟨v,hv,hu.only,fun i => by simpa using hu.atIndex i⟩

end Fast.Tab
