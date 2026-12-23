module

public import Inv.Table

@[expose] public section
namespace Inv.RAM
open E

/-- The in-register parameters used by the packet operations. -/
structure Config (q : Scale) (r : Tape) : Prop where
  rk : r 1 = q.K
  rl : r 2 = q.L
  rn : r 3 = q.N
  rr : r 4 = q.R
  rd : r 5 = q.D
  rt : r 6 = q.T

variable {q : Scale} {r : Tape} {m : Heap} {B i l v : Nat} {xs ys : List Nat}

theorem Config.extend (h : Config q r) (i x : Nat) (hi : 6 < i) : Config q (put r i x) := by
  rcases h with ⟨a,b,c,d,e,f⟩
  constructor <;> simp only [put_ne (show 1 ≠ i by omega), put_ne (show 2 ≠ i by omega),
    put_ne (show 3 ≠ i by omega), put_ne (show 4 ≠ i by omega), put_ne (show 5 ≠ i by omega),
    put_ne (show 6 ≠ i by omega)] <;> assumption

theorem Config.el (h : Config q r) : Eval q.w q.s r m (reg 2) q.L :=
  .regEq h.rl (q.small (Nat.le_of_lt q.lkn))

theorem Config.ek (h : Config q r) : Eval q.w q.s r m (reg 1) q.K :=
  .regEq h.rk (q.small (Nat.le_of_lt q.kn))

theorem Config.en (h : Config q r) : Eval q.w q.s r m (reg 3) q.N :=
  .regEq h.rn (q.small (Nat.le_refl _))

theorem Config.er (h : Config q r) : Eval q.w q.s r m (reg 4) q.R :=
  .regEq h.rr (q.small q.rn)

theorem Config.ed (h : Config q r) : Eval q.w q.s r m (reg 5) q.D :=
  .regEq h.rd (q.small q.dn)

theorem Config.et (h : Config q r) : Eval q.w q.s r m (reg 6) q.T :=
  .regEq h.rt (q.linear (by have := q.tn; omega))

theorem Config.epow {f : E} (h : Config q r) (he : Eval q.w q.s r m f l)
    (hl : l ≤ q.L) : Eval q.w q.s r m (pow2 (reg 2 * f)) (q.R^l) := by
  have hb := Nat.le_trans (Nat.mul_le_mul_left q.L hl) q.sqle
  have ht := q.small (Nat.le_trans hb (Nat.le_of_lt q.kn))
  exact ((h.el.mul he ht).pow (q.shift hb)).change (Nat.pow_mul 2 q.L l)

/-- Put a fragment at the end of a sequence in bank 3. The caller supplies its
base, the old length, and the packed fragment in registers 20 through 22. -/
def pushCode : Code :=
  .bind 23 (reg 20 + reg 21 / reg 2) <|
  .bind 24 (read 3 (reg 23) + pow2 (reg 2 * (reg 21 % reg 2)) * reg 22) <|
    .store 3 (reg 23) (reg 24 % reg 5) ▷ .store 3 (reg 23 + 1) (reg 24 / reg 5)

/-- Meaning of the two consecutive stores. -/
def pushed (q : Scale) (m : Heap) (i l v : Nat) : Heap :=
  let j := i+l/q.L
  let z := joinWord q.R q.L (m 3) i l v
  wr (wr m 3 j (z%q.D)) 3 (j+1) (z/q.D)

@[simp] theorem pushed_here (q : Scale) (m : Heap) (i l v : Nat) :
    pushed q m i l v 3 = spill (m 3) (i+l/q.L) (joinWord q.R q.L (m 3) i l v) q.D := by
  simp [pushed, spill]

@[simp] theorem pushed_other {b : Bank} (h : b ≠ 3) :
    pushed q m i l v b = m b := by simp [pushed, h]

theorem pushed_holds (hc : Holds q.R q.L (m 3) i xs)
    (hx : Digits q.R xs) (hy : Digits q.R ys) (hl : ys.length ≤ q.L) :
    Holds q.R q.L (pushed q m i xs.length (pack q.R ys) 3) i (xs ++ ys) := by
  rw [pushed_here]
  exact hc.push q.rpos q.lpos hx hy hl

theorem pushed_away {j : Nat} (h : j < i ∨ i+l+1 < j) :
    pushed q m i l v 3 j = m 3 j := by
  rw [pushed_here]
  apply spill_out
  have := Nat.div_le_self l q.L
  exact h.imp (fun a => Nat.lt_of_lt_of_le a (Nat.le_add_right i _)) (fun a => by omega)

theorem runPush (cfg : Config q r) (hc : Holds q.R q.L (m 3) i xs)
    (hx : Digits q.R xs) (hy : Digits q.R ys) (hl : ys.length ≤ q.L)
    (hi : i+xs.length+1 < q.s)
    (ri : r 20 = i) (rl : r 21 = xs.length) (rv : r 22 = pack q.R ys) :
    Run q.w q.s pushCode r m (pushed q m i xs.length (pack q.R ys)) 40 := by
  let j := i + xs.length/q.L
  have hj : j+1 < q.s := by unfold j; have := Nat.div_le_self xs.length q.L; omega
  have hj0 : j < q.s := by omega
  have ei : Eval q.w q.s r m (reg 20) i := .regEq ri (q.addr (by omega))
  have el : Eval q.w q.s r m (reg 21) xs.length := .regEq rl (q.addr (by omega))
  have ej := ei.add (el.div cfg.el q.lpos) (q.addr hj0)
  let r1 := put r 23 j
  have c1 := cfg.extend 23 j (by decide)
  have e1 : Eval q.w q.s r1 m (reg 23) j := .regEq put_eq (q.addr hj0)
  have old : m 3 j < q.D := by
    unfold j
    rw [hc.tail q.lpos]
    apply (hx.drop _).pack_bound q.rpos
    rw [tail_len q.lpos]
    exact Nat.le_of_lt (Nat.mod_lt _ q.lpos)
  have e2 := e1.load (b := 3) hj0 rfl (q.small (Nat.le_trans (Nat.le_of_lt old) q.dn))
  have e3 : Eval q.w q.s r1 m (reg 21) xs.length := .regEq (by simp [r1, rl]) el.word
  have e4 := c1.epow (e3.rem c1.el q.lpos) (Nat.le_of_lt (Nat.mod_lt _ q.lpos))
  have e5 : Eval q.w q.s r1 m (reg 22) (pack q.R ys) :=
    .regEq (by simp [r1, rv])
      (q.small (Nat.le_trans (Nat.le_of_lt (hy.pack_bound q.rpos hl)) q.dn))
  let z := joinWord q.R q.L (m 3) i xs.length (pack q.R ys)
  have hz : z < 2^q.w := by
    have h := hc.join_lt q.rpos q.lpos hx hy hl
    rw [Nat.pow_add] at h
    exact Nat.lt_trans h (q.prod (by have := q.dn; unfold Scale.D at *; omega)
      (by have := q.dn; unfold Scale.D at *; omega))
  have ez : Eval q.w q.s r1 m (read 3 (reg 23) +
      pow2 (reg 2 * (reg 21 % reg 2)) * reg 22) z :=
    e2.add (e4.mul e5 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hz)) hz
  let r2 := put r1 24 z
  have c2 := c1.extend 24 z (by decide)
  have ej2 (m : Heap) : Eval q.w q.s r2 m (reg 23) j :=
    .regEq (by simp [r2, r1]) (q.addr hj0)
  have ez2 (m : Heap) : Eval q.w q.s r2 m (reg 24) z := .regEq put_eq hz
  exact (Run.bind ej (.bind ez
    (.seq (.store (ej2 _) hj0 ((ez2 _).rem c2.ed q.dpos))
      (.store ((ej2 _).add (.one (q := q)) (q.addr hj)) hj ((ez2 _).div c2.ed q.dpos))))).more
    (by decide)

def appendCode (base len val : E) : Code :=
  .bind 20 base (.bind 21 len (.bind 22 val pushCode))

theorem runAppend {base len val : E} {t : Nat}
    (cfg : Config q r) (hc : Holds q.R q.L (m 3) i xs)
    (hx : Digits q.R xs) (hy : Digits q.R ys) (hl : ys.length ≤ q.L)
    (hi : i+xs.length+1 < q.s) (hb : Eval q.w q.s r m base i)
    (hn : Eval q.w q.s (put r 20 i) m len xs.length)
    (hv : Eval q.w q.s (put (put r 20 i) 21 xs.length) m val (pack q.R ys))
    (ht : base.cost + len.cost + val.cost + 43 ≤ t) :
    Run q.w q.s (appendCode base len val) r m (pushed q m i xs.length (pack q.R ys)) t := by
  have c := ((cfg.extend 20 i (by decide)).extend 21 xs.length (by decide)).extend 22
    (pack q.R ys) (by decide)
  have run := runPush c hc hx hy hl hi (by simp) (by simp) put_eq
  exact (Run.bind hb (.bind hn (.bind hv run))).more (by omega)

end Inv.RAM
