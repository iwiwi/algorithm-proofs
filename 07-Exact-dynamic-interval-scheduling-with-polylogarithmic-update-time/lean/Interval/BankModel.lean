module

public import Interval.StepTheorem

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

/- The two physical arrays. The first, once frozen, is read-only. A
worker can append only to live. The unique switch is at settlement. -/
structure Banks (τ : Domain) where
  cold : Heap τ
  live : Heap τ

def Banks.count (b : Banks τ) := b.cold.length + b.live.length

def Sees (b : Banks τ) (h : Heap τ) := h <+: b.live ∨ h <+: b.cold

def hot : Port → Bool
  | .first => false
  | .border => false
  | .rope => true
  | .panel => true
  | .source => true
  | .tag => false
  | .key => false
  | .maybe => false
  | .flag => false
  | .value => false
  | .choice => false
  | .batch => false
  | .median => false
  | .table => true
  | .jobs => false
  | .halves => false
  | .region => true
  | .revision => true
  | .stack => true
  | .item => false
  | .slots => false
  | .tokens => false
  | .split => false
  | .tree => false
  | .path => false
  | .moved => false
  | .routed => false
  | .setup => false
  | .operation => true
  | .depth => false
  | .finished => true
  | .number => false

variable {a d : Port} {b c : Banks τ} {h g : Heap τ}

/-- A head transition changes the array in only three ways. -/
inductive Shift (b : Banks τ) : Port → Banks τ → Prop where
  | stay (a) : Shift b a b
  | write {a l} : hot a = true → b.live <+: l → l.length ≤ b.live.length+5 →
      Shift b a ⟨b.cold,l⟩
  | freeze : b.cold = [] → Shift b .finished ⟨b.live,[]⟩

theorem sees_live (b : Banks τ) : Sees b b.live := .inl ⟨[],by simp⟩
theorem sees_frozen (b : Banks τ) : Sees b b.cold := .inr ⟨[],by simp⟩

theorem Sees.extend (r : Sees b h) (s : Shift b a c) : Sees c h := by
  cases s with
  | stay => exact r
  | write _ p _ => exact r.imp_left (fun v => v.trans p)
  | freeze e =>
    rcases r with x|x
    · exact .inr x
    · rw [e] at x
      exact .inl x

theorem Shift.size (s : Shift b a c) :
    b.count ≤ c.count ∧ c.count ≤ b.count+5 := by
  cases s with
  | stay => omega
  | write _ p e =>
    have := p.length_le
    simp only [Banks.count]
    omega
  | freeze e => simp [Banks.count,e]

theorem Shift.upper (s : Shift b a c) (w : hot a = true → hot d = true)
    (ne : a ≠ .finished) : Shift b d c := by
  cases s with
  | stay => exact .stay _
  | write x y z => exact .write (w x) y z
  | freeze => contradiction

theorem Shift.same (s : Shift b a c) (u : hot a = false) : b = c := by
  cases s with
  | stay => rfl
  | write v _ _ => simp [v] at u
  | freeze => simp [hot] at u

theorem Shift.fixed (s : Shift b a c) (u : a ≠ .finished) : b.cold = c.cold := by
  cases s with
  | stay | write => rfl
  | freeze => contradiction

end Storage
end Engine
end Interval.Live
