module

public import Fast.Term

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

structure Room (d w s : Nat) : Prop where
  width : 8 ≤ d
  space : 0 < s
  wide : 2*d+2 ≤ w

structure Ready (d j : Nat) (r : Tape) {A : Type} (ρ v : A → Nat) : Prop where
  depth : 5 < j
  wd : r 4 = d
  up : r 5 = 2^d
  ids : ∀ a, ρ a < j
  regs : ∀ a, r (ρ a) = v a
  vals : ∀ a, v a < 2^d

variable {A : Type} {d j w s : Nat} {r : Tape} {ρ v : A → Nat} {m : Heap}
    {x y : Nat} {e f : E}

theorem Ready.next (h : Ready d j r ρ v) (x : Nat) : Ready d (j+1) (put r j x) ρ v := by
  have h1 := h.depth
  refine ⟨by omega, (put_ne (by omega)).trans h.wd, (put_ne (by omega)).trans h.up,
    fun a => Nat.lt_succ_of_lt (h.ids a), fun a => ?_, h.vals⟩
  exact (put_ne (Nat.ne_of_lt (h.ids a))).trans (h.regs a)

theorem Ready.push (h : Ready d j r ρ v) (hx : x < 2^d) :
    Ready d (j+1) (put r j x) (extend ρ j) (extend v x) := by
  have g := h.next x
  refine ⟨g.depth,g.wd,g.up,?_,?_,?_⟩
  · rintro (_|a)
    · exact Nat.lt_succ_self _
    exact g.ids a
  · rintro (_|a)
    · exact put_eq
    exact g.regs a
  · rintro (_|a)
    · exact hx
    exact g.vals a

theorem Room.word (h : Room d w s) (hx : x ≤ 2^d) : x < 2^w :=
  Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) (by have := h.wide; omega))

theorem Room.double (h : Room d w s) (hx : x < 2^d) (hy : y < 2^d) : x+y < 2^w := by
  have hh : 2^d * 2 < 2^w := by
    rw [← Nat.pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by have := h.wide; omega)
  omega

theorem Room.product (h : Room d w s) (hx : x < 2^d) (hy : y < 2^d) : x*y < 2^w := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy))
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by have := h.wide; omega)

theorem Room.one (h : Room d w s) : Eval w s r m 1 1 :=
  .lit (h.word (Nat.pow_pos (by decide)))

theorem Ready.base (h : Ready d j r ρ v) (q : Room d w s) :
    Eval w s r m U (2^d) := .regEq h.up (q.word (Nat.le_refl _))

theorem Ready.size (h : Ready d j r ρ v) (q : Room d w s) :
    Eval w s r m D d := .regEq h.wd (q.word (Nat.le_of_lt Nat.lt_two_pow_self))

def ws (m : Heap) (x : Nat) : Heap := wr m 31 0 x

@[simp] theorem ws_ws (m : Heap) (x y : Nat) : ws (ws m x) y = ws m y := by
  funext b i
  by_cases e : b = 31 <;> by_cases h : i = 0 <;> simp [ws,wr,put,e,h]

theorem Room.tmp (q : Room d w s) (hx : x < 2^d) : Eval w s r (ws m x) Tab.tmp x :=
  Eval.load .zero q.space (by simp [ws]) (q.word (Nat.le_of_lt hx))

theorem Room.save (q : Room d w s) (h : Eval w s r m e x) :
    Run w s (Tab.save e) r m (ws m x) (1+e.cost+1) := .store .zero q.space h

theorem Room.over (q : Room d w s) (h : Eval w s r (ws m x) e y) :
    Run w s (Tab.save e) r (ws m x) (ws m y) (1+e.cost+1) := by
  simpa only [ws_ws] using q.save h

theorem Arithmetic.sound (op : Arithmetic) (q : Room d w s)
    (a : Eval w s r m e x) (b : Eval w s r m f y) (hx : x < 2^d) (hy : y < 2^d) :
    Eval w s r m (op.expr e f) (op.op x y) := by
  have v := b.add q.one (q.word hy)
  cases op with
  | add => exact a.add b (q.double hx hy)
  | sub => exact a.sub b
  | mul => exact a.mul b (q.product hx hy)
  | quot => exact a.div v (Nat.zero_lt_succ _)
  | rem => exact a.rem v (Nat.zero_lt_succ _)
  | lt => exact a.test b

theorem Arithmetic.cost (op : Arithmetic) :
    (op.expr (.reg j) tmp % U).cost ≤ 10 := by cases op <;> exact Nat.le_of_ble_eq_true rfl

theorem sum_cost {i k : Nat} (h : 8 ≤ d) (a : i ≤ k) (b : x ≤ k) :
    (2^d)^i + 2^d * ((2^d)^x + 40) + 40 ≤ (2^d)^(k+2) := by
  have he := enough h
  have hp : 0 < 2^d := by omega
  have hi := Nat.pow_le_pow_right hp a
  have hx := Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_right hp b)
  have hl := Nat.mul_le_mul_left ((2^d)^(k+1)) he
  have h1 : 2^d ≤ (2^d)^(k+1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ k+1 by omega)
  have h2 := Nat.pow_le_pow_right hp (Nat.le_succ k)
  rw [Nat.pow_succ (2^d) (k+1)]
  rw [Nat.pow_succ'] at hl h1 h2 ⊢
  rw [Nat.mul_add]
  omega

theorem bin_cost {i k : Nat} (h : 8 ≤ d) (a : i ≤ k) (b : x ≤ k) :
    (2^d)^i + (2^d)^x + 40 ≤ (2^d)^(k+2) := by
  have hp := enough h
  have h1 := Nat.le_mul_of_pos_left ((2^d)^x+40) (show 0 < 2^d by omega)
  exact Nat.le_trans (by omega) (sum_cost h a b)

end Fast.Tab
