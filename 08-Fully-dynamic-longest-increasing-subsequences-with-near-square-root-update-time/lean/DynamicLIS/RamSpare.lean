module

public import DynamicLIS.RamLedger

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable {v v' v'' : Device K}

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

/-- Byte content of the complete array, including the part after
the current cut. An old pointer may be stale but still fits an address.
The stronger active-prefix invariant is used before any dereference. -/
def AllWords (W : Nat) (B : Buffer K) :=
  ∀ i,Sized W B.cells.size (B.read i).1 ∧ Sized W B.cells.size (B.read i).2

theorem Blank.words (P : Blank K) (W : Nat) : AllWords W P.mem := by
  intro i
  have he : P.mem.read i=nullCell := congrArg (fun h => h.read i) P.empty
  rw [he]
  exact ⟨Sized.nat (Nat.zero_le _),Sized.nat (Nat.zero_le _)⟩

theorem AllWords.reset (h : AllWords W B) : AllWords W B.reset := h

/-- A bounded sequence of consecutive writes, tracked within one tick. -/
inductive Added (B : Buffer K) : Buffer K → Prop where
  | same : Added B B
  | put {S : Buffer K} (r w : Ref K) : Added B S → Added B (S.push r w)

theorem Added.tail (h : Added B B') (hi : B'.used≤i) :
    B.cells.size≤B'.cells.size ∧ B'.read i=B.read i := by
  induction h with
  | same => exact ⟨Nat.le_refl _,rfl⟩
  | @put S r w _ ih =>
    have hw := S.writes r w
    obtain ⟨hs,he⟩ := ih (by omega)
    have hread := congrArg (fun g => g.read i) (S.view_push r w)
    change (S.push r w).read i=(if i=S.used then (r,w) else S.read i) at hread
    rw [ite_eq_right (by omega),he] at hread
    exact ⟨by omega,hread⟩

theorem AllWords.add (h : AllWords W B) (ha : Added B B') (hc : Clean W B'.view) :
    AllWords W B' := by
  intro i
  by_cases hi : i<B'.used
  · obtain ⟨h₁,h₂⟩ := hc i hi
    exact ⟨h₁.mono B'.cut,h₂.mono B'.cut⟩
  obtain ⟨hs,he⟩ := ha.tail (Nat.le_of_not_lt hi)
  rw [he]
  exact ⟨(h i).1.mono hs,(h i).2.mono hs⟩

theorem Added.edit (h : Added B R.mem) (ed : Edit K) : Added B (R.withEdit ed).mem :=
  .put _ _ (.put _ _ (.put _ _ h))

theorem Added.packet (R : Bank K) (f r w : Ref K) : Added R.mem (R.withPacket f r w).mem :=
  .put _ _ (.put _ _ (.put _ _ .same))

theorem CPU.added (cpu : CPU K) : Added cpu.mem cpu.step.mem := by
  rcases cpu.mem_step with he|⟨r,w,he⟩
  · rw [he];exact .same
  rw [he]
  exact .put _ _ .same

end DynamicLIS.Square.RAM
