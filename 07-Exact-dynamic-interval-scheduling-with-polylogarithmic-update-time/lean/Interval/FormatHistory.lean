module

public import Interval.FormatCall

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

open Storage (entry after Banks)
open Online (Span Request Reply Checks Driven PoolState ticket)

variable {w : Params} {a : Engine.Action τ} {tight : Narrow w}
   {q : Reply τ} {xs : Jobs τ} {es : List (Request τ)}
variable {c : Shell}

def stepAction (q : Reply τ) (e : Request τ) : Engine.Action τ :=
  .edit q.server.core (ticket q.server.pool e).edit

/-- Read-only accounting over consecutive public replies. -/
def totals (w : Params) (a : Engine.Action τ) (q : Reply τ)
    (c : Shell) : List (Request τ) → Layout.Tally
  | [] => tally w a c
  | e::es => (tally w a c).add (totals w (stepAction q e)
      (Online.edit w q.server e) (update q.server.pool e) es)

/-- The same physical call handles the actual user action and produces
the reported public state. The last call is included on an empty tail. -/
def Trace (w : Params) (tight : Narrow w) (a : Engine.Action τ) (q : Reply τ)
    (c : Shell) : List (Request τ) → Prop
  | [] => Report w a q c ∧ physical w tight a q c
  | e::es => (Report w a q c ∧ physical w tight a q c) ∧
      Trace w tight (stepAction q e) (Online.edit w q.server e) (update q.server.pool e) es

theorem measured (link : Report w a q c) (valid : Online.Checks w xs q es)
    (runs : Driven w tight a q es) : Trace w tight a q c es := by
  induction es generalizing a q xs c with
  | nil => exact ⟨link,physical_call link runs.1⟩
  | cons e es ih =>
    obtain ⟨cur,_,_,next⟩ := valid
    obtain ⟨now,_,tail⟩ := runs
    have bound := Online.PoolOk.high cur.keys
    have count := Online.PoolOk.length cur.keys
    have size : q.server.pool.free.length ≤ w.n := by omega
    exact ⟨⟨link,physical_call link now⟩,ih (following size e) next tail⟩

theorem equation (run : Report w a q c ∧ physical w tight a q c) :
    let z := tally w a c
    a.old+a.prior+c.before+z.acquired = Online.disposal q.server+z.released ∧
    q.work = z.steps+z.acquired+z.released := by
  obtain ⟨link,v,b,t,h,d,l,_⟩ := run
  obtain ⟨_,core,time⟩ := Layout.equation l
  have ext := link.handles
  rw [public_buffers] at ext
  simp only [tally,Layout.Tally.add,Online.disposal,link.state,link.work]
  omega

theorem balanced (run : Trace w tight a q c es) :
    let z := totals w a q c es
    let u := Online.usage w q es
    a.old+a.prior+c.before+z.acquired = u.disposal+z.released ∧
    u.work = z.steps+z.acquired+z.released := by
  induction es generalizing a q c with
  | nil =>
    rw [totals,Online.usage]
    exact equation run
  | cons e es ih =>
    obtain ⟨first,tail⟩ := run
    obtain ⟨a1,w1⟩ := equation first
    obtain ⟨a2,w2⟩ := ih tail
    simp only [stepAction,Engine.Action.old,Engine.Action.prior,(shell_update _ _).1] at a2 w2
    simp only [Online.disposal,Phys.outstanding] at a1
    simp only [totals,Online.usage,Layout.Tally.add,stepAction]
    omega

end Format
end Engine
end Interval.Live
