module

public import Fast.Reorder

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Assemble the complete tag word in bank 8 before splitting the records. -/
def nextTags : E := E.read 8 0 +
  pow2 (curr * (E.reg 13 * E.reg 6)) * lookup2 17 (.reg 25) arg

def collect : Code := .store 8 0 0 ▷ .repeat 40 (.reg 12) (.store 8 0 nextTags)

theorem low_step (w z i : ℕ) :
    z % 2^(i*w) + 2^(i*w)*get w z i = z % 2^((i+1)*w) := by
  rw [get,Nat.succ_mul,pow_add,← Nat.mod_mul_right_div_self,
    ← Nat.mod_mod_of_dvd z (dvd_mul_right (2^(i*w)) (2^w)),Nat.mod_add_div]

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m : Heap}
  {b z : ℕ} {xs : List ℕ}

theorem collect_run (h : Fits a q) (cfg : Setup a q r) (t : Loaded q m)
    (hm : stored (q:=q) m (q.rows xs)) (hx : Digits q.R xs) (e : xs.length = q.M)
    (hf : Digits q.s (classify b xs))
    (rb : r 25 = b) (hp : 0 < b) (hb : b ≤ q.R) :
    ∃ v, Run a.w a.s collect r m v (60*q.s) ∧ Only 8 m v ∧
      v 8 0 = enc q.h (classify b xs) := by
  let z := enc q.h (classify b xs)
  have hz : z < q.U := Slice.tagSize (q:=q.toSlice) e hf
  let P (i : ℕ) (v : Heap) := Only 8 m v ∧ v 8 0 = z % 2^(i*(q.B*q.h))
  let m₀ := wr m 8 0 0
  have h0 : P 0 m₀ := ⟨Only.wrote _ _ _ _, by simp [m₀,Nat.mod_one]⟩
  have h1 : Run a.w a.s (.store 8 0 0) r m m₀ 3 := .store .zero h.room.space .zero
  have step (i : ℕ) (hi : i < q.s) (u : Heap) (hu : P i u) :
      ∃ v, Run a.w a.s (.store 8 0 nextTags) (put r 40 i) u v 50 ∧ P (i+1) v := by
    have f := cfg.extend 40 i (by decide)
    have sz := (Nat.mod_le z (2^(i*(q.B*q.h)))).trans_lt hz
    have ez : Eval a.w a.s (put r 40 i) u (.read 8 0) (z%2^(i*(q.B*q.h))) :=
      h.smallRead .zero q.Upos hu.2 sz
    have ei : Eval a.w a.s (put r 40 i) u curr i :=
      .regEq put_eq (h.small (hi.trans q.s_lt).le)
    have ex : Eval a.w a.s (put r 40 i) u arg (q.rows xs ⟨i,hi⟩) :=
      h.smallRead ei (hi.trans q.s_lt) (by rw [hu.1 5 (by decide)]; exact hm ⟨i,hi⟩)
        ((q.rows_lt _ _).trans q.Wcap)
    have eb : Eval a.w a.s (put r 40 i) u (.reg 25) b :=
      .regEq (by simp +decide [rb]) (h.small (hb.trans q.R_lt.le))
    have et : Eval a.w a.s (put r 40 i) u (lookup2 17 (.reg 25) arg)
        (get (q.B*q.h) z i) := by
      apply Eval.change (Recipe.eval2 tags (t.one hu.1 (by decide)).tags h f.toFixed
        eb ex (hb.trans_lt q.R_lt) ((q.rows_lt _ _).trans q.Wcap) hp)
      exact q.tags_rows hx e hf ⟨i,hi⟩
    have hk : i*(q.B*q.h) ≤ a.K := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi.le)).trans (q.Mtags.trans h.Wle)
    have ew := (f.eb (m:=u) h).mul (f.eh h) (a.small (q.Btags.trans (h.Wle.trans a.kn.le)))
    have en := (ei.mul ew (a.small (hk.trans a.kn.le))).pow (a.shift hk)
    have le := low_step (q.B*q.h) z i
    have sl := (Nat.mod_le z (2^((i+1)*(q.B*q.h)))).trans_lt hz
    have e' := (ez.add (en.mul et (h.small (by omega))) (h.small (by omega))).change le
    exact ⟨_,(Run.store (b:=8) .zero h.room.space e').more (by decide),
      hu.1.thenOf (Only.wrote _ _ _ _),by simp⟩
  obtain ⟨v,hv,eu,su⟩ := Run.loopState P 50 (h.rows cfg.toCircuitRegs) h0 step
    (t:=56*q.s) (by simp [E.cost]; have := q.sp; omega)
  have hz' : z < 2^(q.s*(q.B*q.h)) := by
    have hd := enc_le hf
    rw [classify,List.length_map,e] at hd
    rw [← Nat.mul_assoc]
    exact hd
  exact ⟨v,(h1.seq hv).more (by have := q.sp; omega),eu,su.trans (Nat.mod_eq_of_lt hz')⟩

end Fast.Tab
