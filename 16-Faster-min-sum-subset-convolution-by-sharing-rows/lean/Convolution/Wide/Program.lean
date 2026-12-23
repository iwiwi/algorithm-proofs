module

public import Convolution.Wide.Refine
public import Convolution.Wide.Enumeration

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Only n is in the polynomial factor. Even the comparison that decides
whether b is small is charged before using a bound on its magnitude. -/

namespace MSSC.Wide

variable {A I : Type} [Model A] {n k b a : I → Nat} {x : I → A}

theorem header : Within n (fun i => bits (b i)) (fun i => b i+1) := by
  apply ((Within.refl _ _).add ((Poly.const 1).within _)).mono
  intro i
  simpa [bits] using Nat.log2_le_self (b i)

def takeNat (h : Fast n x b) : Long n (fun i => b i+1) x (fun i => (b i:Int)) := by
  have w : Within n (fun i => bits (b i)) (fun i => b i+1) := header
  refine ⟨h.before ((Work.cast b).budget w),?_⟩
  simpa only [Int.natAbs_natCast] using w

def compare (u : Known n x a) (h : Fast n x b) :
    Work n x (fun i => decide (a i ≤ b i)) (fun i => (b i+1)) := by
  let v i := if (a i:Int) ≤ (b i:Int) then (1:Int) else 0
  have g : Work n x v (fun i => (b i+1)) :=
    ((Long.short u.cast _).op (takeNat h) .le fun _ _ => rfl).code
  have s : Small n v := Small.int ((Small.const 1).le fun i => by unfold v; split <;> decide)
  apply (g.finish (((Fast.id _).see s).eq (.int _ 1))).change
  intro i
  unfold v; split <;> simp <;> omega

def dimension : Param Input.n Input.data Input.n := ⟨(Fast.id _).fst,Poly.base _⟩

def test (q : Nat) :
    Work Input.n Input.data (fun x => decide (16 < x.n) && decide (x.b < 2^(x.n/q)))
      (fun x => x.b+1) := by
  have h := compare (dimension.div q).pow2 (Fast.id _).snd.fst
  have a := ((Known.nat _ 17).le dimension.known).attach (fun x => decide (2^(x.n/q) ≤ x.b))
  apply (h.save ((a.and (Fast.id _).snd.not).work _)).change
  intro x
  by_cases e : x.b < 2^(x.n/q)
  · simp [e,Nat.not_le_of_lt e,show 17 ≤ x.n ↔ 16 < x.n by omega]
  · simp [e,Nat.le_of_not_gt e]

def choose : Work Input.n Input.data (fun x => narrow x.n x.b) allowance :=
  (test 6).weaken fun _ => Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    (Nat.le_mul_of_pos_right _ (peak_positive _))

theorem decode_pay : Within Input.n (fun x => 2^x.n * (x.b+1)^2) allowance :=
  .by_le fun x => by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cube_peak x.n)

def scanTables : Work Input.n Input.raw Input.data (fun x => 2^x.n * (x.b+1)) := by
  have h := Fast.id (n := Input.n) Input.raw
  have hn : Param Input.n Input.raw Input.n := ⟨h.fst,Poly.base _⟩
  have hp := fun x : Input => Nat.succ_pos x.b
  have hb : Within Input.n Input.b (fun x => x.b+1) := .by_le fun _ => Nat.le_succ _
  have hf := read (v := Input.f) hn hp (.refl _ _) hb h.snd.snd.fst
    (fun _ _ => Nat.le_of_lt (Input.smallF ..)) Input.offF
  have hg := read (v := Input.g) hn hp (.refl _ _) hb h.snd.snd.snd
    (fun _ _ => Nat.le_of_lt (Input.smallG ..)) Input.offG
  exact (h.fst.work _).both ((h.snd.fst.work _).both (hf.both hg))

def tables : Work Input.n Input.raw Input.data allowance := scanTables.budget (lower_bill decode_pay)

abbrev Low := {x : Input // narrow x.n x.b = true}
abbrev High := {x : Input // narrow x.n x.b = false}

def first : Source (fun x : Low => x.val.n) (fun x => x.val.data) Subtype.val := by
  have hn : Poly (fun x : Low => x.val.n) (fun x => x.val.n) := Poly.base _
  have hb : Small (fun x : Low => x.val.n) (fun x => x.val.b+1) := by
    apply (Small.pow2 hn).le
    intro x
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp x.property).2
    exact Nat.le_trans he (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  exact ⟨⟨hn,hb,fun _ => Nat.succ_pos _,.by_le (fun x => shelf x.property)⟩,Fast.id _⟩

end MSSC.Wide
