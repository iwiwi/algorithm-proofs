module

public import Interval.FormatVolume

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

/-- Activity in the handle service outside the instruction loop. -/
structure Shell where
  steps : Nat
  space : Nat
  before : Nat
  pushed : Nat
  popped : Nat

def labeling (m : Nat) : Shell := ⟨2*m+3,9+3*m,0,0,0⟩

def update (p : PoolState) (e : Request τ) : Shell :=
  let k := p.free.length
  match e with
  | .erase _ => ⟨2,8+k,k,1,0⟩
  | .insert _ => ⟨2,8+k,k,0,Online.transfer p e⟩

theorem shell_update (p : PoolState) (e : Request τ) :
    let c := update p e
    c.before = p.free.length ∧
    c.before+c.pushed = (ticket p e).pool.free.length+c.popped ∧
    c.steps+c.pushed+c.popped = 2+Online.transfer p e ∧ c.space = 8+p.free.length := by
  obtain ⟨k,_|⟨j,s⟩⟩ := p <;> cases e <;>
    simp [update,Online.transfer,ticket,Online.release,Online.issue]

/-- Public data and core outputs share a single cost and space ledger. -/
structure Report (w : Params) (a : Engine.Action τ) (q : Reply τ) (c : Shell) : Prop where
  state : q.server.core = (Device.run w a).state
  answer : q.answer = (Device.run w a).answer
  work : q.work = c.steps+c.pushed+c.popped+(Device.run w a).work
  peak : q.peak = 4096*c.space+(Device.run w a).peak
  handles : c.before+c.pushed = external reply q+c.popped
  cover : c.before+c.pushed ≤ c.space
  limit : c.space ≤ 9+3*w.n

theorem opening {d : List (Span τ)} (size : d.length ≤ w.n) :
    Report w (.start (Online.initial d)) (Online.start w d) (labeling d.length) := by
  obtain ⟨_,_,len,time,high⟩ := Online.loading d 0
  refine ⟨rfl,rfl,?_,?_,?_,Nat.zero_le _,?_⟩
  · simp only [Online.start,Device.start,Online.initial,labeling,time,Nat.add_zero]
  · simp only [Online.start,Device.start,Online.initial,labeling,len,high]
    omega
  · rw [public_buffers]; rfl
  · change 9+3*d.length ≤ _; omega

theorem following (n : q.server.pool.free.length ≤ w.n) (e : Request τ) :
    Report w (.edit q.server.core (ticket q.server.pool e).edit)
      (Online.edit w q.server e) (update q.server.pool e) := by
  obtain ⟨_,h,time,space⟩ := shell_update q.server.pool e
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_⟩
  · rw [time]; rfl
  · rw [space]; rfl
  · rw [public_buffers]; exact h
  · cases e <;> simp only [update] <;> omega
  · omega

def tally (w : Params) (a : Engine.Action τ) (c : Shell) : Layout.Tally :=
  (Layout.tally w a).add ⟨c.steps+2,c.pushed,c.popped⟩

variable {c : Shell}

/-- The bound includes all transient records, including those used
between reserving new space and releasing the old records. -/
def Active (w : Params) (a : Engine.Action τ) (q : Reply τ) (c : Shell) (i : Nat) :=
  let x := entry w a
  let y := after x i
  Secured y ∧ ∃ b, Storage.valid b y ∧ a.old ≤ b.count ∧
    4096*(c.space + b.count + 5 + a.prior + Host.made x (i+1) +
      used y + Scratch.reserve y + a.input + 16) ≤ q.peak

theorem active (link : Report w a q c) {i : Nat} (fits : Device.fits w a i) :
    Active w a q c i := by
  obtain ⟨b,u,p,l⟩ := fits
  refine ⟨secure w a i,b,u,p,?_⟩
  rw [used_ok,link.peak]
  omega

def physical (w : Params) (tight : Narrow w) (a : Engine.Action τ)
    (q : Reply τ) (c : Shell) : Prop :=
  ∃ v b t h d, Device.Ledger w a v b t h d ∧ q.server.core = v.state ∧
    q.answer = v.state.cached ∧ Layout.Pools w a v b t ∧
    (∀ i, i ≤ t → Registers.At w a tight i) ∧
    (∀ i, i < t → Active w a q c i) ∧
    c.space ≤ Layout.blocks w.n ∧ external reply q ≤ Layout.blocks w.n

theorem physical_call (link : Report w a q c) (prof : Layout.Paid w a tight) :
    physical w tight a q c := by
  obtain ⟨v,b,t,h,d,l,p,num⟩ := prof
  refine ⟨v,b,t,h,d,l,link.state.trans l.state,link.answer.trans l.answer,p,num,
    fun _ lt => active link (l.during _ lt),?_,?_⟩
  · have := link.limit
    have := w.pos
    unfold Layout.blocks K; omega
  · have := link.cover
    have := link.handles
    have := link.limit
    have := w.pos
    unfold Layout.blocks K
    omega

end Format
end Engine
end Interval.Live
