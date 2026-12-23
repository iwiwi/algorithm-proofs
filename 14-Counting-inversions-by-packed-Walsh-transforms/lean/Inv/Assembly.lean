module

public import Inv.Determinism
public import Inv.Scale

@[expose] public section
namespace Inv.RAM

instance (n : Nat) : OfNat E n where ofNat := .lit n
instance : Add E where add := .bin .add
instance : Sub E where sub := .bin .sub
instance : Mul E where mul := .bin .mul
instance : Div E where div := .bin .div
instance : Mod E where mod := .bin .rem
scoped infixr:55 " ▷ " => Code.seq

/-- Test for strict inequality. -/
def less (a b : E) : E := .bin .lt a b
/-- A single shifted bit. -/
def pow2 (a : E) : E := .bin .shl 1 a

@[simp] theorem put_eq {α β : Type} [DecidableEq α] {m : α → β} {a : α} {x : β} :
    put m a x a = x := by simp [put]

@[simp] theorem put_ne {α β : Type} [DecidableEq α] {m : α → β} {a b : α} {x : β}
    (h : b ≠ a) : put m a x b = m b := by simp [put, h]

@[simp] theorem wr_self {m : Heap} {b : Bank} {i x : Nat} :
    wr m b i x b = put (m b) i x := put_eq

@[simp] theorem wr_other {m : Heap} {b d : Bank} {i x : Nat} (h : d ≠ b) :
    wr m b i x d = m d := put_ne h

@[simp] theorem cost_lit {n : Nat} : E.cost (OfNat.ofNat n) = 1 := rfl
@[simp] theorem cost_add (a b : E) : (a+b).cost = a.cost+b.cost+1 := rfl
@[simp] theorem cost_sub (a b : E) : (a-b).cost = a.cost+b.cost+1 := rfl
@[simp] theorem cost_mul (a b : E) : (a*b).cost = a.cost+b.cost+1 := rfl
@[simp] theorem cost_div (a b : E) : (a/b).cost = a.cost+b.cost+1 := rfl
@[simp] theorem cost_mod (a b : E) : (a%b).cost = a.cost+b.cost+1 := rfl
@[simp] theorem cost_pow2 (a : E) : (pow2 a).cost = 1+a.cost+1 := rfl
@[simp] theorem cost_less (a b : E) : (less a b).cost = a.cost+b.cost+1 := rfl

variable {w s : Nat} {r : Tape} {m u : Heap} {e f : E} {x y : Nat}

theorem Eval.change (h : Eval w s r m e x) (h' : x = y) : Eval w s r m e y := h' ▸ h

theorem Eval.regEq {i : Nat} (h : r i = x) (hx : x < 2^w) :
    Eval w s r m (.reg i) x := by subst x; exact .reg hx

theorem Eval.load (h : Eval w s r m e x) {b : Bank} (hx : x < s) (hy : m b x = y)
    (hw : y < 2^w) : Eval w s r m (.read b e) y := by subst y; exact .read h hx hw

theorem Eval.add (h : Eval w s r m e x) (g : Eval w s r m f y) (hs : x+y < 2^w) :
    Eval w s r m (e+f) (x+y) := .bin h g trivial hs

theorem Eval.sub (h : Eval w s r m e x) (g : Eval w s r m f y) :
    Eval w s r m (e-f) (x-y) := .bin h g trivial (Nat.lt_of_le_of_lt (Nat.sub_le x y) h.word)

theorem Eval.mul (h : Eval w s r m e x) (g : Eval w s r m f y) (hs : x*y < 2^w) :
    Eval w s r m (e*f) (x*y) := .bin h g trivial hs

theorem Eval.div (h : Eval w s r m e x) (g : Eval w s r m f y) (hy : 0 < y) :
    Eval w s r m (e/f) (x/y) := .bin h g hy (Nat.lt_of_le_of_lt (Nat.div_le_self x y) h.word)

theorem Eval.rem (h : Eval w s r m e x) (g : Eval w s r m f y) (hy : 0 < y) :
    Eval w s r m (e%f) (x%y) := .bin h g hy (Nat.lt_of_le_of_lt (Nat.mod_le x y) h.word)

theorem Eval.pow (h : Eval w s r m e x) (hx : x < w) :
    Eval w s r m (pow2 e) (2^x) := by
  have h1 : 1 < 2^w := by
    simpa using Nat.pow_lt_pow_right (a := 2) (by decide) (show 0 < w by omega)
  apply Eval.change (Eval.bin (op := .shl) (Eval.lit h1) h hx _)
  · exact Nat.one_shiftLeft _
  · simp only [Op.act, Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) hx

theorem Eval.test (h : Eval w s r m e x) (g : Eval w s r m f y) :
    Eval w s r m (less e f) (if x < y then 1 else 0) := by
  apply Eval.bin (op := .lt) h g trivial
  have := g.word
  simp only [Op.act]
  split <;> omega

theorem Eval.lt (h : Eval w s r m e x) (g : Eval w s r m f y) (hlt : x < y) :
    Eval w s r m (less e f) 1 := (h.test g).change (ite_eq_left hlt)

theorem Eval.ge (h : Eval w s r m e x) (g : Eval w s r m f y) (hle : y ≤ x) :
    Eval w s r m (less e f) 0 := (h.test g).change (ite_eq_right (Nat.not_lt_of_ge hle))

theorem Eval.zero : Eval w s r m 0 0 := .lit (Nat.pow_pos (by decide))

theorem Eval.one {q : Scale} : Eval q.w s r m 1 1 := .lit (q.small (Nat.le_of_lt q.np))

theorem Eval.two {q : Scale} : Eval q.w s r m 2 2 := .lit (q.small q.np)

theorem Eval.const {q : Scale} {k : Nat} (h : k ≤ 4096) :
    Eval q.w s r m (.lit k) k := .lit (q.linear (Nat.le_trans h
      (Nat.le_mul_of_pos_right _ q.npos)))

theorem Run.loop {i k : Nat} {p : Code} {ms : Nat → Heap} {ts : Nat → Nat} {t : Nat}
    (he : Eval w s r m e k) (h0 : ms 0 = m) (hk : ms k = u)
    (h : ∀ j, j < k → Run w s p (put r i j) (ms j) (ms (j+1)) (ts j))
    (ht : e.cost + 2 + 2*k + total k ts ≤ t) : Run w s (.repeat i e p) r m u t :=
  (Run.repeat ms ts he h0 hk h).more ht

theorem Run.loopFixed {i k : Nat} {p : Code} (ms : Nat → Heap) (each : Nat) {t : Nat}
    (he : Eval w s r m e k) (h0 : ms 0 = m) (hk : ms k = u)
    (h : ∀ j, j < k → Run w s p (put r i j) (ms j) (ms (j+1)) each)
    (ht : e.cost + 2 + 2*k + k*each ≤ t) : Run w s (.repeat i e p) r m u t :=
  Run.loop (ts := fun _ => each) he h0 hk h (by rw [total_const]; exact ht)

theorem Run.loopVary {i k : Nat} {p : Code} {t : Nat}
    (P : Nat → Heap → Prop) (each : Nat → Nat)
    (he : Eval w s r m e k) (h0 : P 0 m)
    (h : ∀ j, j < k → ∀ v, P j v → ∃ z, Run w s p (put r i j) v z (each j) ∧ P (j+1) z)
    (ht : e.cost + 2 + 2*k + total k each ≤ t) :
    ∃ z, Run w s (.repeat i e p) r m z t ∧ P k z := by
  have h1 : ∀ l, l ≤ k → ∃ ms : Nat → Heap, ms 0 = m ∧ P l (ms l) ∧
      ∀ j, j < l → Run w s p (put r i j) (ms j) (ms (j+1)) (each j) := by
    intro l hl
    induction l with
    | zero => exact ⟨fun _ => m, rfl, h0, by intro j hj; omega⟩
    | succ l ih =>
      obtain ⟨ms,hs,hp,hb⟩ := ih (by omega)
      obtain ⟨z,hz,hq⟩ := h l hl (ms l) hp
      refine ⟨put ms (l+1) z, by simpa using hs, by simpa using hq, ?_⟩
      intro j hj
      by_cases heq : j = l
      · subst j; simpa using hz
      · simp only [put_ne (show j ≠ l+1 by omega), put_ne (show j+1 ≠ l+1 by omega)]
        exact hb j (by omega)
  obtain ⟨ms,hs,hp,hb⟩ := h1 k (Nat.le_refl _)
  exact ⟨ms k, Run.loop (ms:=ms) (ts:=each) he hs rfl hb ht, hp⟩

theorem Run.loopState {i k : Nat} {p : Code} {t : Nat}
    (P : Nat → Heap → Prop) (each : Nat)
    (he : Eval w s r m e k) (h0 : P 0 m)
    (h : ∀ j, j < k → ∀ v, P j v → ∃ z, Run w s p (put r i j) v z each ∧ P (j+1) z)
    (ht : e.cost + 2 + 2*k + k*each ≤ t) :
    ∃ z, Run w s (.repeat i e p) r m z t ∧ P k z :=
  Run.loopVary P (fun _ => each) he h0 h (by rw [total_const]; exact ht)

end Inv.RAM
