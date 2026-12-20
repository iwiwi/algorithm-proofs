module

public import Interval.LayoutSpace

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Layout

open Storage (entry after Banks)

/-- Individual physical pools. A freed host record need not be reused
before the end of the call. Scratch uses its free list throughout. -/
structure During (w : Params) (a : Action τ) (i : Nat) : Prop where
  arrays : ∃ q, Storage.valid q (after (entry w a) i) ∧
    q.live.length + 5 ≤ blocks w.n ∧ q.cold.length ≤ blocks w.n
  scratch : let y := after (entry w a) i
    Engine.scratch y + Scratch.reserve y ≤ blocks w.n
  host : a.prior + Host.made (entry w a) (i+1) ≤ blocks w.n

structure Pools (w : Params) (a : Action τ) (v : Done τ) (c : Banks τ) (t : Nat) : Prop where
  localRoom : 32 ≤ blocks w.n
  incoming : a.input ≤ blocks w.n
  bumped : a.old ≤ c.count ∧ c.count + 5 ≤ blocks w.n
  both : v.state.mem.length + v.dropped + 5 ≤ blocks w.n
  host : a.prior + Host.made (entry w a) t ≤ blocks w.n
  terminal : Phys.host v.state.ctl + retired v ≤ blocks w.n
  cleared : Scratch.acquired (entry w a) t = Scratch.released (entry w a) t
  every : ∀ i, i < t → During w a i

variable {w : Params} {a : Action τ} {v : Done τ} {c : Banks τ} {t h d : Nat}

theorem fits_during (peak : (Device.run w a).peak ≤ Device.limit*w.n)
    {i : Nat} (f : Device.fits w a i) : During w a i := by
  obtain ⟨q,e,_,room⟩ := f
  rw [← block_count] at peak
  simp only [Banks.count] at room
  refine ⟨⟨q,e,by omega,by omega⟩,?_,?_⟩ <;> omega

theorem fits_call (peak : (Device.run w a).peak ≤ Device.limit*w.n)
    (l : Device.Ledger w a v c t h d) : Pools w a v c t := by
  have fit := peak
  rw [l.peak,← block_count] at fit
  have card : c.count = v.state.mem.length + v.dropped := by
    rw [Banks.count,l.live,l.released,Nat.add_comm]
  have := l.writes
  have := l.hosts
  exact ⟨by omega,by omega,⟨by omega,by omega⟩,by omega,by omega,by omega,
    l.leases,fun _ lt => fits_during peak (l.during _ lt)⟩

/-- The end of one edit uses exactly the live occupancy required by
its successor. No allowance depends on the number of preceding calls. -/
theorem transfer (e : Edit τ.T) (l : Device.Ledger w a v c t h d) :
    let x := entry w a
    let a' := Action.edit (Device.run w a).state e
    a'.prior + retired v + Host.cleared x t = a.prior + Host.made x t ∧
      a'.old + v.dropped = a.old + d ∧
      Scratch.released x t = Scratch.acquired x t := by
  simp only [Action.prior,Action.old,l.state]
  exact ⟨l.hosts.symm,l.writes.symm,l.leases.symm⟩

end Layout
end Engine
end Interval.Live
