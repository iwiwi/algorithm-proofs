module

public import Fast.Library

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {a : Inv.Scale} {q : Modulus} {r : Tape} {m u : Heap} {b : Bank}
  {x y z w : ℕ} {e f g k : E} {p : Guard} {t : Function4}

def lookup (b : Bank) (a : E) : E := read b a 0 0 0
def lookup2 (b : Bank) (a c : E) : E := read b a c 0 0

theorem Recipe.eval4 (op : Recipe p t) (stock : Built q b op.term m)
    (h : Fits a q) (cfg : Fixed q r)
    (h₀ : Eval a.w a.s r m e x) (h₁ : Eval a.w a.s r m f y)
    (h₂ : Eval a.w a.s r m g z) (h₃ : Eval a.w a.s r m k w)
    (hx : x<q.U) (hy : y<q.U) (hz : z<q.U) (hw : w<q.U)
    (he : p ⟨q,x,y,z,w,hx,hy,hz,hw⟩) :
    Eval a.w a.s r m (read b e f g k) (t ⟨q,x,y,z,w,hx,hy,hz,hw⟩) :=
  (stock.use h cfg h₀ h₁ h₂ h₃ hx hy hz hw).change (value_of op _ he)

theorem Recipe.eval2 (op : Recipe p t) (stock : Built q b op.term m)
    (h : Fits a q) (cfg : Fixed q r)
    (h₀ : Eval a.w a.s r m e x) (h₁ : Eval a.w a.s r m f y)
    (hx : x<q.U) (hy : y<q.U) (he : p ⟨q,x,y,0,0,hx,hy,q.Upos,q.Upos⟩) :
    Eval a.w a.s r m (lookup2 b e f) (t ⟨q,x,y,0,0,hx,hy,q.Upos,q.Upos⟩) :=
  Recipe.eval4 op stock h cfg h₀ h₁ .zero .zero _ _ _ _ he

theorem Recipe.eval (op : Recipe p t) (stock : Built q b op.term m)
    (h : Fits a q) (cfg : Fixed q r) (h₀ : Eval a.w a.s r m e x)
    (hx : x<q.U) (he : p ⟨q,x,0,0,0,hx,q.Upos,q.Upos,q.Upos⟩) :
    Eval a.w a.s r m (lookup b e) (t ⟨q,x,0,0,0,hx,q.Upos,q.Upos,q.Upos⟩) :=
  Recipe.eval2 op stock h cfg h₀ .zero _ _ he

/-- Register values required by the gate evaluator. -/
structure CircuitRegs (q : Modulus) (r : Tape) : Prop extends Fixed q r where
  count : r 10 = q.gates
  prog : r 11 = q.program
  rows : r 12 = q.s
  radix : r 19 = q.base
  stride : r 20 = q.tw
  digit : r 21 = q.d

theorem CircuitRegs.extend (h : CircuitRegs q r) (i x : ℕ) (hi : 21 < i) :
    CircuitRegs q (put r i x) := by
  refine ⟨h.toFixed.extend i x (by omega),?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [put_ne (show 10≠i by omega),put_ne (show 11≠i by omega),
      put_ne (show 12≠i by omega),put_ne (show 19≠i by omega),put_ne (show 20≠i by omega),
      put_ne (show 21≠i by omega),h.count,h.prog,h.rows,h.radix,h.stride,h.digit]

theorem Fits.smallRead (h : Fits a q) (he : Eval a.w a.s r m e x) (hx : x<q.U)
    (ey : m b x=y) (hy : y<q.U) : Eval a.w a.s r m (.read b e) y :=
  .load he (Fits.place (hx.le.trans h.up)) ey (h.small hy.le)

theorem Fits.rows (h : Fits a q) (c : CircuitRegs q r) : Eval a.w a.s r m (.reg 12) q.s :=
  .regEq c.rows (h.small q.s_lt.le)

theorem Modulus.g_small (q : Modulus) : q.gates < q.U :=
  q.gates_le.trans_lt (q.g_size.trans (q.size_lt.trans q.base_lt))

theorem Modulus.slotsU (q : Modulus) : q.slots q.gates < q.U :=
  (q.gate_space q.gates_le).trans q.base_lt

theorem Fits.gateCount (h : Fits a q) (c : CircuitRegs q r) :
    Eval a.w a.s r m (.reg 10) q.gates := .regEq c.count (h.small q.g_small.le)

def columnE (i : ℕ) : E :=
  (E.reg 11 / pow2 (E.lit i * E.reg 20)) % pow2 (E.reg 20)

def slotE (i : ℕ) (j : E) : E :=
  (columnE i / pow2 (j * E.reg 21)) % E.reg 19

theorem Fits.fieldRead (h : Fits a q) (c : CircuitRegs q r)
    {i : ℕ} (hi : i < 5) (he : Eval a.w a.s r m e x) (hx : x < q.size) :
    Eval a.w a.s r m (slotE i e) (q.atSlot q.program i x) := by
  have h0 := q.tw_lt
  have h1 : q.tw ≤ a.K := (show q.tw ≤ q.D by omega).trans h.Dle
  have h2 : i*q.tw ≤ a.K := (Nat.mul_le_mul_right q.tw hi.le).trans (h0.le.trans h.Dle)
  have h3 : x*q.d ≤ a.K := (Nat.mul_le_mul_right _ hx.le).trans h1
  have h4 : q.d ≤ a.K := (Nat.le_mul_of_pos_left _ q.pos_size).trans h1
  have h5 : q.program < q.U := q.program_lt.trans (Nat.pow_lt_pow_right (by decide) h0)
  have p : Eval a.w a.s r m (E.reg 11) q.program := .regEq c.prog (h.small h5.le)
  have u : Eval a.w a.s r m (E.reg 20) q.tw := .regEq c.stride (a.small (h1.trans a.kn.le))
  have v : Eval a.w a.s r m (E.reg 21) q.d := .regEq c.digit (a.small (h4.trans a.kn.le))
  have w : Eval a.w a.s r m (E.reg 19) q.base := .regEq c.radix (h.small q.base_lt.le)
  have hz := ((Eval.const (by omega : i ≤ 4096)).mul u (a.small (h2.trans a.kn.le))).pow
    (a.shift h2)
  have col := (p.div hz (Nat.pow_pos (by decide))).rem (u.pow (a.shift h1))
    (Nat.pow_pos (by decide))
  have hp := (he.mul v (a.small (h3.trans a.kn.le))).pow (a.shift h3)
  exact (col.div hp (Nat.pow_pos (by decide))).rem w (Nat.pow_pos (by decide))

end Fast.Tab
