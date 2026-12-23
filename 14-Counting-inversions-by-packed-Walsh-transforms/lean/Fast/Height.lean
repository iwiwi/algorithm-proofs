module

public import Fast.Install
public import Inv.Program

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def threshold (i : ℕ) := i*2^(8*i)
def heightAt (a : Inv.Scale) (j : ℕ) :=
  Nat.findGreatest (fun i => threshold i ≤ a.K*a.K) j
def height (a : Inv.Scale) := heightAt a a.K

variable (a : Inv.Scale)

theorem height_le : height a ≤ a.K := Nat.findGreatest_le _

theorem height_fit : threshold (height a) ≤ a.K*a.K :=
  Nat.findGreatest_spec (P:=fun i => threshold i ≤ a.K*a.K)
    (Nat.zero_le a.K) (by simp [threshold])

theorem height_lt : height a < a.K := by
  rcases (height_le a).lt_or_eq with h|h
  · exact h
  have e := height_fit a
  rw [h,threshold] at e
  have h1 : a.K < 2^(8*a.K) :=
    (Nat.lt_two_pow_self (n:=a.K)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left h1 a.pos) e).elim

theorem height_tight : a.K*a.K < threshold (height a+1) := by
  exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun i => threshold i ≤ a.K*a.K)
    (n:=a.K) (Nat.lt_succ_self _) (height_lt a))

theorem threshold_mono {i j : ℕ} (e : i ≤ j) : threshold i ≤ threshold j :=
  Nat.mul_le_mul e (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e))

def heightTrial : E := E.reg 6 + 1
def heightBody : Code :=
  .branch (less (E.reg 1*E.reg 1) (heightTrial*pow2 (8*heightTrial))) .skip
    (.store 30 0 heightTrial)
def findHeight : Code :=
  .store 30 0 0 ▷ .repeat 6 (.reg 1) heightBody

theorem trial_fits {i : ℕ} (hi : i ≤ a.K) : threshold i < 2^a.w := by
  have e : i*2^(8*i) ≤ 2^a.K*2^(8*a.K) :=
    Nat.mul_le_mul (hi.trans a.kn.le) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← pow_add] at e
  exact e.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold Inv.Scale.w; omega))

variable {a} {m u : Heap} {r : Tape} {i : ℕ}

theorem findHeight_run (rk : r 1=a.K) (m : Heap) :
    ∃ v, Run a.w a.s findHeight r m v (40*a.N) ∧ Only 30 m v ∧ v 30 0=height a := by
  let m₀ := wr m 30 0 0
  let P (i : ℕ) (v : Heap) := Only 30 m v ∧ v 30 0=heightAt a i
  have ek : Eval a.w a.s r m₀ (.reg 1) a.K := .regEq rk (a.small a.kn.le)
  have h0 : Run a.w a.s (.store 30 0 0) r m m₀ 3 := .store .zero (Fits.place (Nat.zero_le a.N)) .zero
  have p0 : P 0 m₀ := ⟨Only.wrote _ _ _ _,by simp [m₀,heightAt]⟩
  have step (i : ℕ) (hi : i < a.K) (v : Heap) (e : P i v) :
      ∃ z, Run a.w a.s heightBody (put r 6 i) v z 30 ∧ P (i+1) z := by
    have h := a.kn
    have ki : Eval a.w a.s (put r 6 i) v (.reg 1) a.K :=
      .regEq (by simp +decide [rk]) (a.small h.le)
    have ei : Eval a.w a.s (put r 6 i) v heightTrial (i+1) :=
      (Eval.regEq put_eq (a.small (hi.trans h).le)).add .one (a.small (by omega))
    have ew := (Eval.const (k:=8) (q:=a) (by decide)).mul ei (a.linear (by omega))
    have ev := ei.mul (ew.pow (by unfold Inv.Scale.w; omega)) (trial_fits a hi)
    have eq := ki.mul ki (a.prod (by omega) (by omega))
    have ht : heightAt a (i+1) = if threshold (i+1) ≤ a.K*a.K then i+1 else heightAt a i :=
      Nat.findGreatest_succ _
    by_cases he : threshold (i+1) ≤ a.K*a.K
    · have run := Run.no (p:=.skip) (eq.ge ev he)
        (Run.store (b:=30) .zero (Fits.place (Nat.zero_le a.N)) ei)
      exact ⟨_,run.more (by decide),e.1.thenOf (Only.wrote _ _ _ _),by simp [ht,he]⟩
    have run := Run.yes (q:=.store 30 0 heightTrial) (eq.lt ev (Nat.lt_of_not_ge he))
      (by decide) Run.skip
    exact ⟨_,run.more (by decide),e.1,by rw [ht,ite_eq_right he]; exact e.2⟩
  obtain ⟨v,hv,ev,av⟩ := Run.loopState (i:=6) P 30 ek p0 step
    (t:=35*a.N) (by simp only [E.cost]; have := a.kn; omega)
  exact ⟨v,(h0.seq hv).more (by have := a.npos; omega),ev,av⟩

end Fast.Tab
