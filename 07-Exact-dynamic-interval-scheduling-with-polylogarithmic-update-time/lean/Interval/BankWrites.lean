module

public import Interval.BankStack

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

variable {b : Banks τ} {a : Port} {g h j : Heap τ}

structure Tail (h g : Heap τ) : Prop where
  inc : h <+: g
  size : g.length ≤ h.length+5

theorem Tail.shift (p : Tail h g) (active : hot a = true) (eq : h = b.live) :
    Shift b a ⟨b.cold,g⟩ :=
  .write active (eq ▸ p.inc) (by rw [← eq]; exact p.size)

theorem one (h : Heap τ) (x : Cell τ) : Tail h (h++[x]) :=
  ⟨⟨[x],rfl⟩,by simp⟩

theorem fork_tail (h : Heap τ) (k : Point τ) (p q : Ptr τ) :
    Tail h (Phys.fork h k p q).mem := one h _

theorem save_tail (h : Heap τ) (r : Nat) (u : Rgn τ) (p : Ptr τ) :
    Tail h (Phys.save h r u p).mem := one h _

theorem parent_tail (h : Heap τ) (x : Token τ) (m : Two τ) (l r : Rgn τ) :
    Tail h (Phys.parent h x m l r).mem := by
  simp only [Phys.parent,Phys.index,Phys.directory,Phys.pair,Phys.Op.same,Phys.push]
  refine ⟨?_,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem balance_tail (h : Heap τ) (k : Point τ) (p q : Ptr τ) :
    Tail h (Phys.balance h k p q).mem := by
  simp only [Phys.balance,Phys.rotateL,Phys.rotateR,Phys.twist,Phys.fork,Phys.push]
  repeat' first | split
  all_goals
    refine ⟨?_,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
    simp (config := {failIfUnchanged := false}) only [List.append_assoc] <;> exact ⟨_,rfl⟩

end Storage
end Engine
end Interval.Live
