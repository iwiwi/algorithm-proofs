module

public import Interval.DeviceLoop

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Device

open Storage (after entry Account Banks)

def expected (x : CodeState τ) (i h : Nat) : Meter :=
  ⟨i,held (after x i),h,Host.made x i,Host.cleared x i,Scratch.acquired x i,Scratch.released x i⟩

theorem first (w : Params) (a : Action τ) :
    boot (entry w a) = expected (entry w a) 0 0 := rfl

theorem advance (x : CodeState τ) (i h : Nat) :
    let y := after x i
    logStep y (next (program τ) y) (expected x i h) =
      expected x (i+1) (max h (scratch y)) := by
  simp only [expected,logStep,held_step,active_eq,after,
    Host.made,Host.cleared,Scratch.acquired,Scratch.released,Scratch.free]

variable {x y z : CodeState τ} {b c : Banks τ} {n h d : Nat}

theorem append (p : Storage.Pathway b y c z n h d) (l j g : Nat)
    (start : after x j = y) :
    profile (n+l) y (expected x j g) =
      profile l z (expected x (j+n) (max g h)) := by
  induction p generalizing j g l with
  | one i s =>
    rw [Nat.add_comm 1,profile]
    have e := advance x j g
    rw [start] at e
    rw [e]
  | @append b c f u v z n h d m k a left right il ir =>
    have eq : after x (j+n) = v := by rw [Storage.after_add,start,left.endAt]
    rw [Nat.add_assoc,il _ _ _ start,ir _ _ _ eq,Nat.add_assoc,Nat.max_assoc]

theorem measured {w : Params} {a : Action τ} {r : Result (State τ)} {v : Done τ}
    (p : Account w a r v c n h d) :
    inspect w a = (.halt v,expected (entry w a) n h) := by
  have z := append p.path (clock w.n-n) 0 0 (x:=entry w a) rfl
  rw [Nat.add_sub_of_le p.clockBound,Nat.zero_add,Nat.zero_max] at z
  rw [inspect,first,z]
  cases clock w.n-n <;> rfl

end Device
end Engine
end Interval.Live
