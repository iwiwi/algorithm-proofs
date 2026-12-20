module

public import Interval.RegisterRoom

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

open Device (CodeState Meter profile expected boot)

theorem split_profile (x : CodeState τ) (m : Meter) (i j : Nat) :
    profile (i+j) x m =
      profile j (profile i x m).1 (profile i x m).2 := by
  induction i generalizing x m with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add]
    cases x with
    | halt => cases j <;> rfl
    | live => exact ih _ _

def high (x : CodeState τ) : Nat → Nat
  | 0 => 0
  | i+1 => max (high x i) (scratch (after x i))

theorem live_before {x y : CodeState τ} {p q : Banks τ} {i t h d : Nat}
    (r : Pathway p x q y t h d) (lt : i < t) :
    ∃ (a : Port) (z : Instr τ a) (s : Stack τ .finished a), after x i = .live z s := by
  induction r generalizing i with
  | one z s =>
    rw [show i = 0 by omega]
    exact ⟨_,z,s,rfl⟩
  | @append _ _ _ _ _ _ n _ _ _ _ _ l _ il ir =>
    by_cases pre : i < n
    · exact il pre
    · rw [show i = n+(i-n) by omega,Storage.after_add,l.endAt]
      exact ir (by omega)

variable {w : Params} {a : Action τ} {xs : Jobs τ} {b : Nat}
   {c : Banks τ} {v : Done τ} {t h d i : Nat} {es : List (Edit τ.T)}

def observedAt (w : Params) (a : Action τ) (i : Nat) :=
  profile i (entry w a) (boot (entry w a))

theorem as_expected (l : Device.Ledger w a v c t h d) (le : i ≤ t) :
    let x := entry w a
    observedAt w a i = (after x i,expected x i (high x i)) ∧ high x i ≤ h := by
  induction i with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨eq,lim⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨_,p,s,e⟩ := live_before (i:=i) l.path le
    refine ⟨?_,Nat.max_le.mpr ⟨lim,scratch_bound l (Nat.le_of_succ_le le)⟩⟩
    unfold observedAt at eq ⊢
    rw [split_profile _ _ i 1,eq,after,high,← Device.advance]
    dsimp only
    rw [e]
    rfl

structure MeterFit (n : Nat) (m : Meter) : Prop where
  steps : m.steps ≤ n
  saved : m.saved ≤ n
  peak : m.high ≤ n
  made : m.made ≤ n
  cleared : m.cleared ≤ n
  leases : m.acquired ≤ n
  free : m.released ≤ n

theorem fits_meter (cur : Device.Current w xs a b es)
    (l : Device.Ledger w a v c t h d) (le : i ≤ t) :
    MeterFit (ceiling w.n) (observedAt w a i).2 := by
  obtain ⟨eq,lim⟩ := as_expected l le
  let x := entry w a
  have save : Device.held (after x i) ≤ scratch (after x i) := by
    cases after x i with
    | live p s => exact Nat.le_add_left _ _
    | halt => exact Nat.zero_le _
  have size : h ≤ ceiling w.n := by
    have g := call_bound cur
    rw [l.peak] at g
    omega
  have st := Nat.le_trans (scratch_bound l le) size
  have cost : (Device.run w a).work ≤ ceiling w.n := cur.localClock
  rw [l.work] at cost
  have up : Host.cleared x i ≤ Host.cleared x t ∧
      Scratch.acquired x i ≤ Scratch.acquired x t ∧
      Scratch.released x i ≤ Scratch.released x t := by
    clear l lim size cost
    induction le with
    | refl => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    | step _ ih => rw [Host.cleared,Scratch.acquired,Scratch.released]; omega
  have step := Host.made_mono x le
  rw [eq]
  constructor <;> simp only [expected,x] at * <;> omega

end Registers
end Engine
end Interval.Live
