module

public import Interval.RegisterWrites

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

def ActFit (m d : Nat) : Live.Action τ → Prop
  | .clear | .keep => True
  | .paint v => Val m d v

def ChoiceFit (m d : Nat) : Choice τ → Prop
  | .cut k => Pos d k
  | .use a => ActFit m d a

def CommandsFit (m d : Nat) : Commands τ → Prop
  | [] => True
  | (x,a)::xs => Pos d x ∧ ActFit m d a ∧ CommandsFit m d xs

def PlanFit (m d : Nat) : Plan τ → Prop
  | .page c => ActFit m d c
  | .node x l r => Pos d x ∧ PlanFit m d l ∧ PlanFit m d r

structure BatchFit (m d : Nat) (b : Batch τ) : Prop where
  list : CommandsFit (2*m) d b.actions
  leaves : b.leaves ≤ m
  time : b.time ≤ m

structure MedianFit (m d : Nat) (v : Median τ) : Prop where
  plan : PlanFit (2*m) d v.plan
  rest : CommandsFit (2*m) d v.rest
  ticks : v.ticks ≤ m

variable {d m : Nat} {xs : Commands τ}

theorem taking {a : Live.Action τ} {s : Sources τ} (f : SourceFit m d s)
    (g : ActFit m d a) : PairFit m d (Phys.taking s a) := by
  cases a with
  | keep => exact f.old
  | clear => exact ⟨trivial,f.base⟩
  | paint => exact ⟨g,g⟩

theorem saying {r : Tag τ} (f : Label m d r) : ActFit m d (say r) := by
  cases r <;> exact f

theorem CommandsFit.head (f : CommandsFit m d xs) :
    Pos d (firstKey xs) ∧ ActFit m d ((xs.head?.map Prod.snd).getD .clear) ∧
    CommandsFit m d xs.tail := by
  cases xs with
  | nil => exact ⟨trivial,trivial,trivial⟩
  | cons z xs => cases z; exact f

theorem cutoff (low : 2 ≤ d) (z : Fence τ) : Pos d (bound z) := by
  cases z with
  | some x => exact center low x.time
  | none => trivial

end Registers
end Engine
end Interval.Live
