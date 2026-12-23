module

public import Fast.Tag
public import Inv.Layout

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Packing mode, also used temporarily with a full bottom group in one word. -/
structure Mode (a : Inv.Scale) (d B : ℕ) (r : Tape) : Prop where
  digit : r 16 = d
  capacity : r 13 = B
  dp : 0 < d
  bp : 0 < B
  fits : B*d ≤ a.K

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m v : Heap}
  {d B i j l z : ℕ} {xs ys : List ℕ}

theorem Setup.mode (f : Setup a q r) (h : Fits a q) : Mode a q.L q.B r :=
  ⟨f.length,f.width,q.Lp,q.Bp,by rw [← q.Wrow]; exact h.Wle⟩

namespace Mode
variable (f : Mode a d B r)
include f

theorem set (j x : ℕ) (hj : 16 < j) : Mode a d B (put r j x) :=
  ⟨by simp [put_ne (show 16≠j by omega),f.digit],
   by simp [put_ne (show 13≠j by omega),f.capacity],f.dp,f.bp,f.fits⟩

theorem extent : (2^d)^B ≤ a.N := by
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) f.fits

theorem dn : d ≤ a.N :=
  ((Nat.le_mul_of_pos_left d f.bp).trans f.fits).trans a.kn.le

theorem bn : B ≤ a.N :=
  ((Nat.le_mul_of_pos_right B f.dp).trans f.fits).trans a.kn.le

theorem ed : Eval a.w a.s r m (.reg 16) d := .regEq f.digit (a.small f.dn)
theorem eb : Eval a.w a.s r m (.reg 13) B := .regEq f.capacity (a.small f.bn)

theorem power {e : E} (h : Eval a.w a.s r m e l) (hl : l ≤ B) :
    Eval a.w a.s r m (pow2 (E.reg 16 * e)) ((2^d)^l) := by
  have he := (Nat.mul_le_mul_right d hl).trans f.fits
  rw [Nat.mul_comm] at he
  exact ((f.ed.mul h (a.small (he.trans a.kn.le))).pow (a.shift he)).change (Nat.pow_mul _ _ _)

theorem word (hx : Digits (2^d) xs) (hl : xs.length ≤ B) : enc d xs ≤ a.N :=
  (hx.pack_bound (by positivity) hl).le.trans f.extent

end Mode

def boundE := pow2 (E.reg 16 * E.reg 13)
def fragment : Code :=
  .bind 48 (E.reg 45 + E.reg 46 / E.reg 13) <|
  .bind 49 (E.read 3 (.reg 48) + pow2 (E.reg 16 * (E.reg 46 % E.reg 13)) * E.reg 47) <|
    .store 3 (.reg 48) (E.reg 49 % boundE) ▷
    .store 3 (E.reg 48 + 1) (E.reg 49 / boundE)

def append (base len val : E) :=
  Code.bind 45 base (.bind 46 len (.bind 47 val fragment))

def spilled (d B : ℕ) (m : Heap) (i l z : ℕ) : Heap :=
  let j := i+l/B
  let x := joinWord (2^d) B (m 3) i l z
  wr (wr m 3 j (x%(2^d)^B)) 3 (j+1) (x/(2^d)^B)

theorem spilled_only (d B : ℕ) (m : Heap) (i l z : ℕ) :
    Only 3 m (spilled d B m i l z) :=
  (Only.wrote _ _ _ _).thenOf (Only.wrote _ _ _ _)

theorem spilled_holds (hc : Holds (2^d) B (m 3) i xs) (hb : 0 < B)
    (hx : Digits (2^d) xs) (hy : Digits (2^d) ys) (hl : ys.length ≤ B) :
    Holds (2^d) B (spilled d B m i xs.length (enc d ys) 3) i (xs ++ ys) := by
  simpa only [spilled,wr_self,spill,enc] using hc.push (by positivity) hb hx hy hl

theorem spilled_out (he : j < i ∨ i+l+1 < j) :
    spilled d B m i l z 3 j = m 3 j := by
  have h : j < i+l/B ∨ i+l/B+1 < j := he.imp (fun e => e.trans_le (Nat.le_add_right _ _))
    (fun e => Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self l B) i) 1) e)
  simp only [spilled,wr_self]
  exact spill_out h

theorem fragment_run (f : Mode a d B r) (hc : Holds (2^d) B (m 3) i xs)
    (hx : Digits (2^d) xs) (hy : Digits (2^d) ys) (hl : ys.length ≤ B)
    (hi : i+xs.length+1 < a.s)
    (ri : r 45 = i) (rl : r 46 = xs.length) (rv : r 47 = enc d ys) :
    Run a.w a.s fragment r m (spilled d B m i xs.length (enc d ys)) 50 := by
  let j := i + xs.length/B
  have hj : j+1 < a.s := by unfold j; have := Nat.div_le_self xs.length B; omega
  have hj0 : j < a.s := by omega
  have ei : Eval a.w a.s r m (.reg 45) i := .regEq ri (a.addr (by omega))
  have el : Eval a.w a.s r m (.reg 46) xs.length := .regEq rl (a.addr (by omega))
  have ej := ei.add (el.div f.eb f.bp) (a.addr hj0)
  let r1 := put r 48 j
  have f1 := f.set 48 j (by decide)
  have e1 : Eval a.w a.s r1 m (.reg 48) j := .regEq put_eq (a.addr hj0)
  have old : m 3 j ≤ a.N := by
    unfold j
    rw [hc.tail f.bp]
    exact f.word (hx.drop _) (by rw [tail_len f.bp]; exact (Nat.mod_lt _ f.bp).le)
  have e2 := e1.load (b:=3) hj0 rfl (a.small old)
  have e3 : Eval a.w a.s r1 m (.reg 46) xs.length := .regEq (by simp [r1,rl]) el.word
  have e4 := f1.power (e3.rem f1.eb f.bp) (Nat.mod_lt _ f.bp).le
  have e5 : Eval a.w a.s r1 m (.reg 47) (enc d ys) :=
    .regEq (by simp [r1,rv]) (a.small (f.word hy hl))
  let x := joinWord (2^d) B (m 3) i xs.length (enc d ys)
  have hz : x < 2^a.w := by
    have h := hc.join_lt (by positivity) f.bp hx hy hl
    rw [Nat.pow_add] at h
    have := f.extent
    exact h.trans (a.prod (by omega) (by omega))
  have ez : Eval a.w a.s r1 m (E.read 3 (.reg 48) +
      pow2 (E.reg 16 * (E.reg 46 % E.reg 13)) * E.reg 47) x :=
    e2.add (e4.mul e5 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hz)) hz
  let r2 := put r1 49 x
  have f2 := f1.set 49 x (by decide)
  have ej2 (m : Heap) : Eval a.w a.s r2 m (.reg 48) j := .regEq (by simp [r2,r1]) (a.addr hj0)
  have ex2 (m : Heap) : Eval a.w a.s r2 m (.reg 49) x := .regEq put_eq hz
  have ed (m : Heap) : Eval a.w a.s r2 m boundE ((2^d)^B) := f2.power f2.eb (le_refl _)
  exact (Run.bind ej (.bind ez
    (.seq (.store (ej2 _) hj0 ((ex2 _).rem (ed _) (by positivity)))
      (.store ((ej2 _).add (.one (q:=a)) (a.addr hj)) hj ((ex2 _).div (ed _) (by positivity)))))).more
    (by decide)

theorem append_run {base len val : E} {t : ℕ}
    (f : Mode a d B r) (hc : Holds (2^d) B (m 3) i xs)
    (hx : Digits (2^d) xs) (hy : Digits (2^d) ys) (hl : ys.length ≤ B)
    (hi : i+xs.length+1 < a.s) (hb : Eval a.w a.s r m base i)
    (hn : Eval a.w a.s (put r 45 i) m len xs.length)
    (hv : Eval a.w a.s (put (put r 45 i) 46 xs.length) m val (enc d ys))
    (ht : base.cost + len.cost + val.cost + 53 ≤ t) :
    Run a.w a.s (append base len val) r m (spilled d B m i xs.length (enc d ys)) t := by
  have c := ((f.set 45 i (by decide)).set 46 xs.length (by decide)).set 47
    (enc d ys) (by decide)
  have run := fragment_run c hc hx hy hl hi (by simp) (by simp) put_eq
  exact (Run.bind hb (.bind hn (.bind hv run))).more (by omega)

end Fast.Tab
