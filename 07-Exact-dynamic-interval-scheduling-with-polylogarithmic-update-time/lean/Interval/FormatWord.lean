module

public import Interval.FormatHistory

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

structure Small (w : Params) (q : Reply τ) : Prop where
  handle : ∀ i, q.handle = some i → i < w.n
  top : q.server.pool.top ≤ w.n
  free : ∀ i ∈ q.server.pool.free, i < w.n
  length : q.server.pool.free.length ≤ w.n
  clock : q.work < 2^Registers.bits w.n
  space : q.peak < 2^Registers.bits w.n
  answer : q.answer < 2^Registers.bits w.n

theorem core_bound (run : physical w tight a q c) :
    (Device.run w a).work ≤ 16*Registers.ceiling w.n ∧
    q.answer ≤ 2*Registers.ceiling w.n := by
  obtain ⟨v,b,t,h,d,l,_,ans,p,r,_⟩ := run
  have last := r t (Nat.le_refl t)
  have final := last.operands.values
  rw [last.step,l.path.endAt] at final
  have done : Registers.DoneFit (Registers.ceiling w.n) (Registers.ceiling w.n) v := final
  refine ⟨?_,by rw [ans]; exact done.state.cache⟩
  have m := last.meter
  rw [(Registers.as_expected l (Nat.le_refl t)).1] at m
  obtain ⟨ticks,_,_,made,cleared,acquired,released⟩ := m
  have := p.terminal
  have := l.writeBound
  have := done.dropped
  have lim := (Registers.capacity_room w).2.1
  rw [← Layout.block_count] at lim
  have := p.localRoom
  rw [l.work]
  simp only [Device.expected] at ticks made cleared acquired released
  omega

def Brief (w : Params) (c : Shell) :=
  c.steps+c.pushed+c.popped ≤ 2*w.n+3

theorem short (w : Params) (p : PoolState) (e : Request τ) : Brief w (update p e) := by
  rw [Brief,(shell_update p e).2.2.1]
  have := (Online.one p e).1
  omega

theorem small (r : Report w a q c ∧ physical w tight a q c) (ok : Online.Snapshot w.n xs q)
    (handle : ∀ i, q.handle = some i → i < w.n) (brief : Brief w c) : Small w q := by
  obtain ⟨time,ans⟩ := core_bound r.2
  have top := Online.PoolOk.high ok.keys
  have len := Online.PoolOk.length ok.keys
  have big := Registers.binary w.n
  have cap := (Registers.capacity_room w).1
  have pos := w.pos
  unfold Registers.span at big
  unfold K at cap
  refine ⟨handle,top,?_,by omega,?_,Nat.lt_of_le_of_lt ok.storage (Layout.fit w.n pos),by omega⟩
  · intro i mem
    exact Nat.lt_of_lt_of_le (List.mem_range.mp (ok.keys.cover.subset
      (List.mem_append.mpr (.inl mem)))) top
  · rw [r.1.work]
    unfold Brief at brief
    omega

def Fields (w : Params) (q : Reply τ) : List (Request τ) → Prop
  | [] => Small w q
  | e::es => Small w q ∧ Fields w (Online.edit w q.server e) es

theorem response {e : Request τ} (r : Online.Response w.n xs e q.handle) :
    ∀ i, q.handle = some i → i < w.n := by
  intro i h
  rw [h] at r
  cases e with
  | insert => exact r.1
  | erase => contradiction

theorem widths (r : Trace w tight a q c es) (ok : Online.Checks w xs q es)
    (handle : ∀ i, q.handle = some i → i < w.n) (brief : Brief w c) :
    Fields w q es := by
  induction es generalizing a q xs c with
  | nil => exact small r ok handle brief
  | cons e es ih =>
    obtain ⟨snap,_,resp,next⟩ := ok
    exact ⟨small r.1 snap handle brief,ih r.2 next (response resp) (short w q.server.pool e)⟩

end Format
end Engine
end Interval.Live
