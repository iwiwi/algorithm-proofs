module

public import Fast.Memory

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def keyReg : Key → ℕ
  | .height => 6
  | .chunk => 7
  | .modulus => 8
  | .normal => 9
  | .x => 13
  | .y => 14
  | .z => 15
  | .w => 16

def extract (i : ℕ) : E := (E.reg 12 / pow2 (D*E.lit i)) % U

def generate (b : Bank) (t : Table) : Code :=
  .bind 13 (extract 0) <| .bind 14 (extract 1) <|
  .bind 15 (extract 2) <| .bind 16 (extract 3) <|
  t.compile 17 keyReg ▷ .store b (.reg 12) tmp

def fill (b : Bank) (t : Table) : Code :=
  .repeat 12 (pow2 (D*4)) (generate b t)

def cell (q : Modulus) (i : ℕ) : Entry :=
  ⟨q,part q.U i 0,part q.U i 1,part q.U i 2,part q.U i 3,
    Nat.mod_lt _ q.Upos,Nat.mod_lt _ q.Upos,Nat.mod_lt _ q.Upos,Nat.mod_lt _ q.Upos⟩

def termValue (q : Modulus) (t : Table) (i : ℕ) :=
  let e := cell q i
  value t q e.x e.y e.z e.w

variable {a : Inv.Scale} {q : Modulus} {r : Tape} {m : Heap} {b : Bank} {t : Table} {i : ℕ}

theorem extract_eval (h : Fits a q) (f : Fixed q r) (e : r 12 = i) (hi : i < q.U^4)
    {j : ℕ} (hj : j ≤ 4) : Eval a.w a.s r m (extract j) (part q.U i j) := by
  have he : q.D*j ≤ a.K := (Nat.mul_le_mul_left _ (show j ≤ 1024 by omega)).trans h.enough
  have ee : Eval a.w a.s r m (E.reg 12) i :=
    .regEq e (a.small (hi.le.trans (h.power (by decide))))
  have p := ((h.dEval (m:=m) f).mul (Eval.const (show j ≤ 4096 by omega))
    (a.small (he.trans a.kn.le))).pow (a.shift he)
  rw [pow_mul] at p
  exact (ee.div p (Nat.pow_pos q.Upos)).rem (h.uEval f) q.Upos

theorem generate_run (h : Fits a q) (f : Fixed q r) (e : r 12 = i) (hi : i < q.U^4)
    (b : Bank) (t : Table) :
    Run a.w a.s (generate b t) r m (wr (ws m (termValue q t i)) b i (termValue q t i))
      (q.U^t.depth+64) := by
  let x := cell q i
  let u := put r 13 x.x
  let v := put u 14 x.y
  let w := put v 15 x.z
  let y := put w 16 x.w
  have f1 := f.extend 13 x.x (by decide)
  have f2 := f1.extend 14 x.y (by decide)
  have f3 := f2.extend 15 x.z (by decide)
  have f4 := f3.extend 16 x.w (by decide)
  have hs : Ready q.D 17 y keyReg (values q x.x x.y x.z x.w) := by
    refine ⟨by decide,f4.rd,f4.ru,?_,?_,x.small⟩
    · intro k; cases k <;> decide
    intro k
    cases k <;> simp +decide [values,keyReg,y,w,v,u,f.rh,f.rl,f.rp,f.rn]
  have hc : Run a.w a.s (t.compile 17 keyReg) y m (ws m (termValue q t i))
      (q.U^t.depth) := t.compiled h.room hs
  have ha : Eval a.w a.s y (ws m (termValue q t i)) (E.reg 12) i :=
    .regEq (by simp +decide [y,w,v,u,e]) (a.small (hi.le.trans (h.power (by decide))))
  have ht : termValue q t i < 2^q.D := t.bound q.width x.small
  have h0 := hc.seq (Run.store (b:=b) ha (Fits.place (hi.le.trans (h.power (by decide))))
    (h.room.tmp ht))
  have h1 := Run.bind (i:=16) (extract_eval (m:=m) h f3
    (by simp +decide [e,w,v,u] : w 12 = i) hi (by decide : 3 ≤ 4)) h0
  have h2 := Run.bind (i:=15) (extract_eval (m:=m) h f2
    (by simp +decide [e,v,u] : v 12 = i) hi (by decide : 2 ≤ 4)) h1
  have h3 := Run.bind (i:=14) (extract_eval (m:=m) h f1
    (by simp +decide [e,u] : u 12 = i) hi (by decide : 1 ≤ 4)) h2
  apply (Run.bind (i:=13) (extract_eval h f e hi (by decide : 0 ≤ 4)) h3).more
  simp only [extract,tmp,cost_mod,cost_div,cost_pow2,D,U,E.cost]
  omega

theorem fill_time (h : Fits a q) (ht : t.depth ≤ 512) :
    (pow2 (D*4)).cost + 2 + 2*q.U^4 + q.U^4 * (q.U^t.depth+64) ≤ 80*a.N := by
  have e := h.power (show 4 ≤ 1024 by decide)
  have f := h.power (show 4+t.depth ≤ 1024 by omega)
  have := a.npos
  rw [Nat.mul_add,← pow_add]
  change 5+2+_+_ ≤ _
  omega

theorem fill_run (h : Fits a q) (f : Fixed q r) (b : Bank) (bs : b ≠ 31) (ht : t.depth ≤ 512) :
    ∃ u, Run a.w a.s (fill b t) r m u (80*a.N) ∧ Built q b t u ∧
      ∀ j, j ≠ b → j ≠ 31 → u j = m j := by
  let inv := fun k (v : Heap) => (∀ i, i < k → v b i = termValue q t i) ∧
    ∀ j, j ≠ b → j ≠ 31 → v j = m j
  have he : q.D*4 ≤ a.K := (Nat.mul_le_mul_left _ (show 4 ≤ 1024 by decide)).trans h.enough
  have hn := ((h.dEval (m:=m) f).mul (Eval.const (by decide : 4 ≤ 4096))
    (a.small (he.trans a.kn.le))).pow (a.shift he)
  rw [pow_mul] at hn
  obtain ⟨u,hu,ha,hb⟩ := Run.loopState (i:=12) (p:=generate b t) inv (q.U^t.depth+64) hn
    ⟨by simp,fun _ _ _ => rfl⟩ (fun i hi v hv => by
      refine ⟨_,generate_run h (f.extend 12 i (by decide)) put_eq hi b t,?_,?_⟩
      · intro j hj
        by_cases hj' : j = i
        · subst j; simp
        simp [ws,hj',bs,hv.1 j (by omega)]
      · intro j hj hj'
        simp [ws,hj,hj',hv.2 j hj hj']) (fill_time h ht)
  refine ⟨u,hu,?_,hb⟩
  intro x y z w hx hy hz hw
  rw [ha (address q.U x y z w) (address_lt hx hy hz hw)]
  obtain ⟨h0,h1,h2,h3⟩ := parts hx hy hz hw
  simp only [termValue,cell,h0,h1,h2,h3]

end Fast.Tab
