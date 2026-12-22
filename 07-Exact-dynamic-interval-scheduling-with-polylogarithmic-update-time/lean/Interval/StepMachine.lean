module

public import Interval.StepFrames

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

variable {a b c : Port}

/-- An actual nonempty execution prefix. Only live states step. -/
inductive Steps (P : Code τ) : Config τ b → Config τ b → Nat → Nat → Prop where
  | one {a : Port} (x : Instr τ a) (s : Stack τ b a) :
      Steps P (.live x s) (next P (.live x s)) 1 (scratch (.live x s))
  | append {x y z n m h g} : Steps P x y n h → Steps P y z m g →
      Steps P x z (n+m) (max h g)

variable {P : Code τ} {x y : Config τ b} {n m g h : Nat}

theorem Steps.drive (s : Steps P x y n h) (extra t p : Nat) :
    Engine.drive P (n+extra) x t p =
    Engine.drive P extra y (t+n) (max p h) := by
  induction s generalizing extra t p with
  | one => rw [Nat.add_comm 1,Engine.drive]
  | append _ _ il ir =>
    rw [Nat.add_assoc,il,ir,Nat.add_assoc,Nat.max_assoc]

theorem drive_halt (P : Code τ) (v : Payload τ b) (extra t p : Nat) :
    drive P extra (.halt v) t p = (⟨.halt v,t,p⟩ : Reading τ b) := by
  cases extra <;> rfl

end Engine
end Interval.Live
