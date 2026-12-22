module

public import Interval.LiveStackMemory

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
open OrderedKeys (Token Tree)
variable {τ : Domain}

namespace RAM

/-- Only the last frame pointer and a cursor are needed by the caller.
Access to the old heap can end immediately after the handoff. -/
structure Resident (s : Store τ) where
  cells : Heap τ
  root : F cells s.core.frames
  ordered : Ordered cells
  fits : cells.length ≤ 5*s.live

structure Room where
  arena : Nat
  temp : Nat

def reserveFor (prior : Nat) (v : Transaction τ) (u : Option (Transaction τ)) : Room :=
  match u with
  | none => ⟨prior+v.heap,v.temp⟩
  | some y => ⟨prior+v.heap+y.heap,max v.temp y.temp⟩

def replacement (w : Params) (s : Store τ) (v : Transaction τ) : Option (Transaction τ) :=
  if s.age+1 < w.n then
    if s.delta+v.heap < capacity w then none else some (refresh v.core)
  else some (reset w v.core)

def during (w : Params) (s : Store τ) (v : Transaction τ) : Room :=
  reserveFor s.live v (replacement w s v)

/-- The prefix with the full intermediate update and the fresh arena
(if present) coexist. Dropping a whole prefix is the only reclamation.
Even billing one operation per discarded cell is amortized below. -/
structure Cycle (h : Heap τ) (w : Params) (v : Transaction τ) (cap : Room)
    (r : Result (Store τ)) where
  mid : StepRun h v
  oldOK : Ordered h
  final : Resident r.state
  freed : Nat
  handoff : (final.cells = mid.dst ∧ freed = 0) ∨ freed = mid.dst.length
  room : final.cells.length+freed ≤ 5*cap.arena
  peak : r.peak = words w cap.arena cap.temp
  price : final.cells.length+freed ≤ h.length+10*r.work

variable {h : Heap τ} {w : Params} {s : Store τ} {v u : Transaction τ}
  {cap : Room} {r : Result (Store τ)}

def Cycle.high (c : Cycle h w v cap r) := c.final.cells.length+c.freed

def Cycle.writes (c : Cycle h w v cap r) := c.high-h.length

theorem Cycle.contains (c : Cycle h w v cap r) :
    Ordered c.mid.dst ∧ h.length ≤ c.mid.dst.length ∧ c.mid.dst.length ≤ c.high := by
  refine ⟨c.mid.grew.order c.oldOK,c.mid.grew.keep.length_le,?_⟩
  unfold high
  rcases c.handoff with ⟨eq,_⟩|eq <;> rw [eq] <;> omega

theorem Cycle.conservation (c : Cycle h w v cap r) :
    h.length+c.writes = c.final.cells.length+c.freed ∧ c.writes ≤ 10*r.work := by
  have a := c.contains
  have b := c.price
  unfold writes
  change _ ∧ c.mid.dst.length ≥ h.length ∧ _ ≤ c.final.cells.length+c.freed at a
  unfold high
  omega

theorem start_paid (w : Params) (xs : Pool τ.T) :
    (beginEpoch w xs).heap ≤ 2*(beginEpoch w xs).work := by
  let t := Tree.median xs.length ((arrange xs).map OrderedKeys.finish)
  have h := build_le w none t xs .empty
  simp only [beginEpoch,Meter.setup,t] at *
  omega

theorem reset_paid (w : Params) (v : Core τ) : (reset w v).heap ≤ 2*(reset w v).work := by
  have := start_paid w (members v.frames)
  simp only [reset]
  omega

theorem refresh_paid (v : Core τ) : (refresh v).heap ≤ 2*(refresh v).work := by
  simp only [refresh]
  cases v.frames <;> simp only [evacuate] <;> omega

def init (w : Params) (xs : Pool τ.T) :
    let v := beginEpoch w xs
    Cycle [] w v (reserveFor 0 v none) (openStore w xs) := by
  let mid := starting w xs
  have a := mid.grew.size
  have b := start_paid w xs
  have paid : mid.dst.length ≤ 5*(beginEpoch w xs).heap := by simpa using! a
  exact ⟨mid,ordered_nil,⟨_,mid.result,mid.grew.order ordered_nil,
    by simp only [openStore,finishResult,Store.live]; omega⟩,
    0,Or.inl ⟨rfl,rfl⟩,by simp only [reserveFor]; omega,
    by simp only [openStore,finishResult,reserveFor,Nat.zero_add],
    by simp only [openStore,finishResult]; omega⟩

def stay (p : Resident s) (mid : StepRun p.cells v) (fast : v.heap ≤ 2*v.work) :
    Cycle p.cells w v (reserveFor s.live v none)
      (finishResult w v.core (s.age+1) s.seed (s.delta+v.heap) v.work
        (s.live+v.heap) v.temp) := by
  have a := mid.grew.size
  have b := p.fits
  refine ⟨mid,p.ordered,⟨_,mid.result,mid.grew.order p.ordered,?_⟩,0,
    Or.inl ⟨rfl,rfl⟩,?_,rfl,?_⟩
  · simp only [finishResult,Store.live] at *; omega
  · simp only [reserveFor]; omega
  · simp only [finishResult]; omega

def switch (p : Resident s) (mid : StepRun p.cells v) (fast : v.heap ≤ 2*v.work)
    (fresh : StepRun [] u) (paid : u.heap ≤ 2*u.work) (a : Nat) :
    Cycle p.cells w v (reserveFor s.live v (some u))
      (finishResult w u.core a u.heap 0 (v.work+u.work)
        (s.live+v.heap+u.heap) (max v.temp u.temp)) := by
  have high := mid.grew.size
  have base := p.fits
  have new := fresh.grew.size
  rw [List.length_nil] at new
  refine ⟨mid,p.ordered,⟨_,fresh.result,fresh.grew.order ordered_nil,?_⟩,
    mid.dst.length,Or.inr rfl,?_,rfl,?_⟩
  · simp only [finishResult,Store.live]; omega
  · simp only [reserveFor]; omega
  · simp only [finishResult]; omega

def step (w : Params) (p : Resident s) (e : Edit τ.T) :
    let v := stage w s.core e
    Cycle p.cells w v (during w s v) (advance w s e) := by
  let mid := staging w s.core e p.root
  have fast := stage_le w s.core e
  simp only [advance,close,during,replacement]
  split
  · split
    · exact stay p mid fast
    · exact switch p mid fast (refreshing _) (refresh_paid _) _
  · exact switch p mid fast (resetting w _) (reset_paid w _) _

end RAM
end Interval.Live
