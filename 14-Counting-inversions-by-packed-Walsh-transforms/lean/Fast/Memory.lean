module

public import Fast.Recipes

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- One base-U address for four small arguments. -/
def address (u x y z w : ℕ) := x + u*(y + u*(z+u*w))

def part (u a i : ℕ) := a/u^i % u

theorem address_lt {u x y z w : ℕ} (hx : x<u) (hy : y<u) (hz : z<u) (hw : w<u) :
    address u x y z w < u^4 := by
  have h (a b t : ℕ) (ha : a<u) (hb : b<t) : a+u*b < u*t := by
    have hh := Nat.mul_le_mul_left u hb
    rw [Nat.mul_succ] at hh
    omega
  unfold address
  rw [pow_succ',pow_succ' u 2,pow_succ' u 1,pow_one]
  exact h _ _ _ hx (h _ _ _ hy (h _ _ _ hz hw))

theorem parts {u x y z w : ℕ} (hx : x<u) (hy : y<u) (hz : z<u) (hw : w<u) :
    let a := address u x y z w
    part u a 0=x ∧ part u a 1=y ∧ part u a 2=z ∧ part u a 3=w := by
  have h : 0 < u := by omega
  have s (b i : ℕ) : part u b (i+1) = part u (b/u) i := by
    rw [part,part,Nat.div_div_eq_div_mul,pow_succ']
  have e (b : ℕ) : part u b 0 = b%u := by simp [part]
  dsimp only [address]
  simp only [s,e,Nat.add_mul_div_left _ _ h,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hw,
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hz,zero_add,true_and]

structure Fits (a : Inv.Scale) (q : Modulus) : Prop where
  enough : q.D*1024 ≤ a.K

structure Fixed (q : Modulus) (r : Tape) : Prop where
  rd : r 4 = q.D
  ru : r 5 = q.U
  rh : r 6 = q.h
  rl : r 7 = q.ell
  rp : r 8 = q.p
  rn : r 9 = q.normal

variable {a : Inv.Scale} {q : Modulus} {r : Tape} {m : Heap} {b : Bank} {t : Table}

theorem Fixed.extend (h : Fixed q r) (i x : ℕ) (hi : 9 < i) :
    Fixed q (put r i x) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor <;> simp [put,show 4≠i by omega,show 5≠i by omega,show 6≠i by omega,
    show 7≠i by omega,show 8≠i by omega,show 9≠i by omega , *]

namespace Fits
variable (h : Fits a q)
include h

theorem room : Room q.D a.w a.s :=
  ⟨q.width,Nat.mul_pos (by decide) a.npos,by have := h.enough; unfold Inv.Scale.w; omega⟩

theorem Dle : q.D ≤ a.K := by have := h.enough; omega

theorem power {i : ℕ} (e : i ≤ 1024) : q.U^i ≤ a.N := by
  rw [Slice.U,Inv.Scale.N,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ e).trans h.enough)

theorem up : q.U ≤ a.N := by simpa using h.power (show 1 ≤ 1024 by decide)

theorem small {x : ℕ} (e : x ≤ q.U) : x < 2^a.w := a.small (e.trans h.up)

omit h in
theorem place {x : ℕ} (e : x ≤ a.N) : x < a.s := by
  unfold Inv.Scale.s
  have := a.npos
  omega

theorem Wle : q.W ≤ a.K := by
  have := h.Dle
  unfold Slice.D at this
  omega

theorem wl {x : ℕ} (e : x ≤ 128*q.W) : x ≤ a.K := e.trans h.Dle

theorem uEval (f : Fixed q r) : Eval a.w a.s r m U q.U :=
  .regEq f.ru (h.small (le_refl _))
theorem dEval (f : Fixed q r) : Eval a.w a.s r m D q.D :=
  .regEq f.rd (a.small (h.Dle.trans a.kn.le))

end Fits

/-- Read-only semantics of a fully populated lookup bank. -/
def Built (q : Modulus) (b : Bank) (t : Table) (m : Heap) :=
  ∀ x y z w, x<q.U → y<q.U → z<q.U → w<q.U →
    m b (address q.U x y z w) = value t q x y z w

def index (x y z w : E) : E := x + U*(y + U*(z+U*w))
def read (b : Bank) (x y z w : E) : E := .read b (index x y z w)

theorem index_eval (h : Fits a q) (f : Fixed q r)
    {x y z w : ℕ} {e₀ e₁ e₂ e₃ : E} (h₀ : Eval a.w a.s r m e₀ x)
    (h₁ : Eval a.w a.s r m e₁ y) (h₂ : Eval a.w a.s r m e₂ z) (h₃ : Eval a.w a.s r m e₃ w)
    (hx : x<q.U) (hy : y<q.U) (hz : z<q.U) (hw : w<q.U) :
    Eval a.w a.s r m (index e₀ e₁ e₂ e₃) (address q.U x y z w) := by
  have e := (address_lt hx hy hz hw).le.trans (h.power (by decide))
  unfold address at e
  have h' (v : ℕ) : v ≤ q.U*v := Nat.le_mul_of_pos_left _ q.Upos
  have ey := (h' _).trans (by exact le_trans (Nat.le_add_left _ x) e)
  have ez := (h' _).trans (by exact le_trans (Nat.le_add_left _ y) ey)
  exact h₀.add ((h.uEval f).mul (h₁.add ((h.uEval f).mul
    (h₂.add ((h.uEval f).mul h₃ (a.small (by omega))) (a.small ez)) (a.small (by omega)))
      (a.small ey)) (a.small (by omega))) (a.small e)

theorem Built.use (g : Built q b t m) (h : Fits a q) (f : Fixed q r)
    {x y z w : ℕ} {e₀ e₁ e₂ e₃ : E} (h₀ : Eval a.w a.s r m e₀ x)
    (h₁ : Eval a.w a.s r m e₁ y) (h₂ : Eval a.w a.s r m e₂ z) (h₃ : Eval a.w a.s r m e₃ w)
    (hx : x<q.U) (hy : y<q.U) (hz : z<q.U) (hw : w<q.U) :
    Eval a.w a.s r m (read b e₀ e₁ e₂ e₃) (value t q x y z w) := by
  let i : Entry := ⟨q,x,y,z,w,hx,hy,hz,hw⟩
  exact Eval.load (index_eval h f h₀ h₁ h₂ h₃ hx hy hz hw)
    (Fits.place ((address_lt hx hy hz hw).le.trans (h.power (by decide))))
    (g _ _ _ _ hx hy hz hw) (h.small (t.bound q.width i.small).le)

theorem Built.keep (h : Built q b t m) {u : Heap} (e : u b = m b) : Built q b t u := by
  unfold Built; rw [e]; exact h

end Fast.Tab
