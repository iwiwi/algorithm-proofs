module

public import Interval.HostLoad

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

/-- The transition equation is local. Counters here are observers,
and no program receives any of them. -/
structure Accounting (l r : Load) (i j : Nat) : Prop where
  cells : l.live + i = r.live + j
  pending : r.due + j ≤ l.due
  births : i ≤ 1
  drops : j ≤ 1

theorem unchanged (p : Load) : Accounting p p 0 0 :=
  ⟨rfl,Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩

theorem Accounting.hold {l r : Load} {i j : Nat} (h : Accounting l r i j) (p : Load) :
    Accounting (l.add p) (r.add p) i j := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨by simp only [Load.add]; omega,by simp only [Load.add]; omega,c,d⟩

attribute [local simp] newEntry clearEntry newReturn

end Host
end Engine
end Interval.Live
