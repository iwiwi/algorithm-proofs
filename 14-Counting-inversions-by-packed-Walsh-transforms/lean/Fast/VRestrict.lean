module

public import Fast.VTime
public import Fast.ShiftTime

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

variable {a : Inv.Scale} {m v : Heap} {p : Code} {xs : List ℕ} {t : ℕ}

theorem transfer {s : ℕ} (res : Result xs m) (bound : xs.length < s)
    (data : ∀ b i, i < s → v b (i+Arith.reserve b) = m b i) :
    Result xs v := by
  constructor
  · have e := data 1 0 (by omega)
    simp +decide [Arith.reserve] at e
    exact e.trans res.scalar
  intro i hi
  have e := data 9 i (hi.trans bound)
  simp +decide [Arith.reserve] at e
  exact e.trans (res.entries i hi)

def expanded (a : Inv.Scale) (p : Code) (t : ℕ) :=
  350*a.N+(Shift.weight (Arith.compile p)+1)*(3500*a.N+(Arith.weight p+1)*t+1)+1

theorem restrict (ha : a=scale xs.length)
    (hr : Run a.w a.s p (init xs.length) (start xs) m t) (res : Result xs m) :
    ∃ v, Run (Arith.wide a) (Shift.capacity a) (Shift.restricted p)
      (init xs.length) (start xs) v (expanded a p t) ∧ Result xs v := by
  obtain ⟨u,hu,su⟩ := Arith.prepare_run ha
  obtain ⟨w,hw,sw⟩ := Arith.simulate hr (Nat.lt_succ_self _) su
  have h1 : Run (Arith.wide a) (Arith.cells a) (Arith.compile p)
      (init xs.length) (start xs) w (3500*a.N+(Arith.weight p+1)*t+1) := hu.seq hw
  have hn : xs.length < a.s := by
    have h : xs.length < a.N := ha.symm ▸ Inv.Scale.nlt _
    unfold Inv.Scale.s; omega
  have res' := transfer res hn sw.data
  obtain ⟨z,hz,sz⟩ := Shift.startup_run ha
  obtain ⟨y,hy,sy⟩ := Shift.simulate h1 (Nat.lt_succ_self _) sz
  exact ⟨y,hz.seq hy,transfer res' (show xs.length < Arith.cells a by unfold Arith.cells; omega)
    sy.data⟩

theorem expansion (p : Code) (a : Inv.Scale) (ht : 3200*a.N ≤ t) :
    expanded a p t ≤ Shift.extra p*(Arith.factorOf p*t) := by
  let e := 3500*a.N+(Arith.weight p+1)*t+1
  have h : e ≤ Arith.factorOf p*t := by
    rw [Arith.factorOf,add_mul]
    unfold e
    rw [add_mul (Arith.weight p),one_mul]
    have := a.npos
    omega
  apply le_trans _ (Nat.mul_le_mul_left (Shift.extra p) h)
  change 350*a.N+(Shift.weight _+1)*e+1 ≤ _
  rw [Shift.extra,add_mul,add_mul,one_mul]
  have : 350*a.N+1 ≤ e := by unfold e; omega
  omega

theorem restricted_time (p : Code) (n : ℕ) :
    let a := scale n
    (expanded a p (3200*a.N+budget a))^4*(a.K.log2+1) ≤ Shift.overhead p * limit n a.K := by
  let a := scale n
  apply (Nat.mul_le_mul_right (a.K.log2+1)
    (Nat.pow_le_pow_left (expansion p a (Nat.le_add_right _ _)) 4)).trans
  rw [Shift.overhead,mul_pow,mul_pow (Arith.factorOf _),mul_assoc,mul_assoc,
    mul_assoc ((Shift.extra p)^4) _ (limit _ _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (time n))

theorem limited (e : a=scale xs.length) (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v t, Run (Arith.wide a) (Shift.capacity a) (Shift.restricted onWords)
      (init xs.length) (start xs) v t ∧ Result xs v ∧
      t^4*(a.K.log2+1) ≤ Shift.overhead onWords * limit xs.length a.K := by
  obtain ⟨u,hu,eu⟩ := onWords_run e hx
  obtain ⟨v,hv,ev⟩ := restrict e hu eu
  refine ⟨v,_,hv,ev,?_⟩
  subst a
  exact restricted_time _ _

end Fast.Vec
