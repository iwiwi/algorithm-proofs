module

public import Interval.RegisterWord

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

def History (w : Params) (a : Action τ) (tight : Narrow w) : List (Edit τ.T) → Prop
  | [] => Call w a tight
  | e::es => Call w a tight ∧ History w (.edit (Device.run w a).state e) tight es

variable {w : Params} {a : Action τ} {xs : Jobs τ} {b : Nat}
   {c : Banks τ} {v : Done τ} {t h d i : Nat} {es : List (Edit τ.T)}

theorem history (tight : Narrow w) (r : Ready w a)
    (z : Device.Verified w xs a b es) (legal : LegalStream w.n xs es) :
    History w a tight es := by
  induction es generalizing a b xs with
  | nil => exact call tight r z
  | cons e es ih =>
    obtain ⟨cur,tail⟩ := z
    exact ⟨call tight r cur,ih (ready_edit cur legal.1) tail legal.2⟩

theorem canonical (n : Nat) (pos : 0 < n) : Narrow (Eval.byCapacity n pos) := by
  have t := (effective_ok (Eval.byCapacity n pos)).1
  rw [(automatic n pos).1] at t
  exact t

/-- Exact online answers and all measured costs, including a separate
constant-time read per call and disposal of the final state. The
initial arguments are only capacity, initial jobs and legal edits.
History also verifies the active temporary records inside every call. -/
theorem deterministic (n : Nat) (pos : 0 < n) (xs : Jobs τ) (es : List (Edit τ.T))
    (valid : Valid n xs) (legal : LegalStream n xs es) :
    let w := Eval.byCapacity n pos
    let budget := Device.limit*(n.log2+2)*(xs.length+1) + Device.limit*(n.log2+2)^3*es.length
    let r := Device.start w xs
    let u := Device.usage w r es
    Device.Verified w xs (.start xs) budget es ∧
    answerChecks (Device.machine τ) w (Device.limit*n) xs r budget es ∧
    u.work+u.disposal ≤ budget ∧ u.peak ≤ Device.limit*n ∧
    History w (.start xs) (canonical n pos) es ∧
    Arithmetic (scale w (canonical n pos)) ∧
    span n < 2^bits n := by
  obtain ⟨z,a,t,s,_⟩ := Device.deterministic n pos xs es valid legal
  exact ⟨z,a,t,s,history (canonical n pos) valid z legal,arith _,binary n⟩

end Registers
end Engine
end Interval.Live
