module

public import Fast.Spill

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

theorem window_eq (w z i B l : ℕ) (hb : 0 < B) (hl : l ≤ B) :
    (get (B*w) z (i/B) + (2^w)^B*get (B*w) z (i/B+1)) /
      (2^w)^(i%B) % (2^w)^l = z/(2^w)^i%(2^w)^l := by
  have e : (2^w)^B=2^(B*w) := by rw [← pow_mul,mul_comm]
  have g : get (B*w) z (i/B+1) = get (B*w) (z/2^(i/B*(B*w))) 1 := by
    rw [get,get,Nat.div_div_eq_div_mul,← pow_add,Nat.succ_mul,one_mul]
  rw [g,e]
  conv => lhs; lhs; lhs; lhs; rw [get]
  have t := low_step (B*w) (z/2^(i/B*(B*w))) 1
  rw [one_mul,add_mul,one_mul,pow_add] at t
  have p : 2^(i/B*(B*w)) = (2^w)^(B*(i/B)) := by
    rw [← pow_mul]; congr 1; ring
  have r := Nat.mod_lt i hb
  have s : 2^(B*w)*2^(B*w) = (2^w)^(i%B)*(2^w)^(B+B-i%B) := by
    rw [← e,← pow_add,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [t,p,s,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _
    (show l ≤ B+B-i%B by omega)),Nat.div_div_eq_div_mul,← pow_add,Nat.div_add_mod]

/-- Two zero cells allow a final empty transfer at any boundary. -/
def Buffer (q : Modulus) (m : Heap) (xs : List ℕ) :=
  ∀ i, i ≤ q.s+1 → m 5 i = get q.W (enc q.L xs) i

def finish : Code :=
  .store 5 (.reg 12) 0 ▷ .store 5 (E.reg 12 + 1) 0

def window (start len : E) : E :=
  let j := start / E.reg 13
  (E.read 5 j + boundE * E.read 5 (j+1)) / pow2 (E.reg 16 * (start % E.reg 13)) %
    pow2 (E.reg 16 * len)

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m u : Heap}
  {i l : ℕ} {xs : List ℕ}

theorem Buffer.keep (h : Buffer q m xs) (e : u 5=m 5) : Buffer q u xs := by
  unfold Buffer; rw [e]; exact h

theorem Fits.extra (h : Fits a q) : q.s+1 < a.s := by
  have := (q.s_lt.trans_le h.up)
  unfold Inv.Scale.s
  omega

theorem finish_run (h : Fits a q) (f : Setup a q r) (hm : stored (q:=q) m (q.rows xs))
    (hx : Digits q.R xs) (hl : xs.length=q.M) :
    ∃ u, Run a.w a.s finish r m u 10 ∧ Only 5 m u ∧ Buffer q u xs := by
  have eb (v : Heap) : Eval a.w a.s r v (.reg 12) q.s := h.rows f.toCircuitRegs
  have r1 := Run.store (b:=5) (eb m) (by have := h.extra; omega) Eval.zero
  have r2 := Run.store (b:=5) ((eb (wr m 5 q.s 0)).add .one (a.addr h.extra)) h.extra Eval.zero
  refine ⟨_,(r1.seq r2).more (by decide),(Only.wrote _ _ _ _).thenOf (Only.wrote _ _ _ _),?_⟩
  intro j hj
  by_cases e : j < q.s
  · simp only [wr_self,put_ne (show j≠q.s+1 by omega),put_ne (show j≠q.s by omega)]
    exact hm ⟨j,e⟩
  have he : enc q.L xs < 2^(j*q.W) := by
    have hz := enc_le hx
    rw [hl,Slice.M,Nat.mul_assoc,← q.Wrow] at hz
    exact hz.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  rw [get,Nat.div_eq_of_lt he,Nat.zero_mod]
  rcases (by omega : j=q.s ∨ j=q.s+1) with rfl|rfl <;> simp

theorem Mode.window_eval {pos len : E} (f : Mode a q.L q.B r) (h : Fits a q)
    (buf : Buffer q m xs) (hx : Digits q.R xs)
    (ep : Eval a.w a.s r m pos i) (el : Eval a.w a.s r m len l)
    (hi : i ≤ q.M) (hl : l ≤ q.B) :
    Eval a.w a.s r m (window pos len) (enc q.L ((xs.drop i).take l)) := by
  have hj : i/q.B ≤ q.s := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hi)
  have e := ep.div f.eb q.Bp
  have er := e.add .one (a.addr (by have := h.extra; omega))
  have read {j : ℕ} {k : E} (ej : Eval a.w a.s r m k j) (hk : j ≤ q.s+1) :
      Eval a.w a.s r m (.read 5 k) (get (q.B*q.L) (enc q.L xs) j) := by
    rw [← q.Wrow]
    exact ej.load (hk.trans_lt h.extra) (buf j hk) (a.small
      ((get_lt _ _ _).le.trans (q.Wcap.le.trans h.up)))
  have ex := read e (by omega)
  have ey := read er (by omega)
  have eD := f.power (m:=m) f.eb (le_refl _)
  have ez := f.power (ep.rem f.eb q.Bp) (Nat.mod_lt _ q.Bp).le
  have ew := f.power el hl
  have lb : 2^(q.B*q.L) ≤ a.N := by rw [← q.Wrow]; exact q.Wcap.le.trans h.up
  have hu (j : ℕ) : get (q.B*q.L) (enc q.L xs) j < a.N := (get_lt _ _ _).trans_le lb
  have g := eD.mul ey (a.prod (f.extent.trans (by omega)) ((hu _).le.trans (by omega)))
  have hh := ex.add g (a.quadratic (by
    have := Nat.mul_le_mul f.extent (hu (i/q.B+1)).le
    have := hu (i/q.B)
    have := Nat.le_mul_of_pos_right a.N a.npos
    rw [Nat.mul_assoc 4096]
    omega))
  apply Eval.change ((hh.div ez (by positivity)).rem ew (by positivity))
  rw [window_eq _ _ _ _ _ q.Bp hl,enc,enc,
    (hx.drop _).pack_take q.Rp,hx.pack_drop q.Rp]

end Fast.Tab
