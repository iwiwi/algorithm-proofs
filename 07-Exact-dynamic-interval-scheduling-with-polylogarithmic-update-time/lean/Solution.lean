module

public import Interval.CensusTheorem

@[expose] public section

set_option linter.unusedVariables false
namespace Interval.Live.Engine
open Interval.Direct Interval.Live.RAM Interval.Live.Eval Interval.Live.Phys
open Interval.OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}
variable {a b d : Port}

open Storage (entry after Banks)
open Online (Request Reply)
open Format (Shell)
open Census (Series Trail pool atStep)

/-- Numerical budgets for shifts, loop parameters, arithmetic and record addresses. -/
def WordLimits (w : Params) : Prop :=
  let m := Registers.ceiling w.n
  (∀ d, d ≤ w.w → 2^d ≤ m) ∧
  (∀ v : Params, v.n = w.n ∧ v.w ≤ w.w → fuel v ≤ m ∧ capacity v ≤ m) ∧
  (∀ i, i ≤ 2*m → 16*(i+16) ≤ 1048576*m) ∧
  (∀ i j, i ≤ 2*m → j ≤ 2*m → 2*i+2*j+16 ≤ 1048576*m) ∧
  (∀ i j, i ≤ 2*m → j < 4096 → 4096*i+j ≤ 1048576*m)

/-- Public handles, their free list, the answer and both measurements fit. -/
def ReplyFits (w : Params) (q : Reply τ) : Prop :=
  let m := 2^Registers.bits w.n
  (∀ i, q.handle = some i → i < w.n) ∧ q.server.pool.top ≤ w.n ∧
  (∀ i ∈ q.server.pool.free, i < w.n) ∧ q.server.pool.free.length ≤ w.n ∧
  q.work < m ∧ q.peak < m ∧ q.answer < m

/-- Every prefix is charged for the same live banks and host records,
including the reservations before a step releases any old records. -/
def Accounted (w : Params) (a : Engine.Action τ) (q : Reply τ) (c : Shell) : Prop :=
  let x := entry w a
  let z := Format.tally w a c
  ∃ v b t h d bs hs, Device.Ledger w a v b t h d ∧
    ReplyFits w q ∧ q.server.core = v.state ∧ q.answer = v.state.cached ∧
    Layout.Pools w a v b t ∧ Series (Storage.prior a) x b t bs ∧ Trail x a.prior hs ∧
    c.before+c.pushed = q.server.pool.free.length+c.popped ∧
    c.before+c.pushed ≤ c.space ∧ c.space ≤ Layout.blocks w.n ∧
    a.old+a.prior+c.before+z.acquired = Online.disposal q.server+z.released ∧
    q.work = z.steps+z.acquired+z.released ∧
    ∀ i, i ≤ t →
      let y := after x i
      let r := Registers.observedAt w a i
      scratch y + 2 ≤ Registers.ceiling w.n ∧ r.1 = y ∧ Registers.MeterFit (Registers.ceiling w.n) r.2 ∧
      4096*(c.space + (bs i).count + 5 + (hs i).length + (pool (atStep y).roles).length +
        Host.fresh y + scratch y + Scratch.reserve y + a.input + 16) ≤ q.peak

/-- Match each public reply to its own computation, including initialization. -/
def Audit (w : Params) (a : Engine.Action τ) (q : Reply τ) (c : Shell)
    (es : List (Request τ)) : Prop :=
  List.rec (motive := fun _ : List (Request τ) => Engine.Action τ → Reply τ → Shell → Prop)
    (Accounted w)
    (fun e _ rest act r sh => Accounted w act r sh ∧ rest (Format.stepAction r e)
      (Online.edit w r.server e) (Format.update r.server.pool e)) es a q c
end Interval.Live.Engine

namespace Scheduling
open Interval Interval.Live Interval.Live.Engine

set_option maxHeartbeats 300000

open Online (Reply Request)
open Engine.Format (Shell)
variable {τ : Domain} {w : Params} {a : Engine.Action τ}
    {q : Reply τ} {c : Shell} {tight : Narrow w}

theorem fromCall (f : Engine.Format.Report w a q c ∧ Engine.Format.physical w tight a q c)
    (r : Census.Call w tight a q c) (s : Engine.Format.Small w q) : Accounted w a q c := by
  obtain ⟨balance,work⟩ := Engine.Format.equation f
  have ext := f.1.handles
  rw [Engine.Format.public_buffers] at ext
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,room,_⟩ := f.2
  obtain ⟨v,b,t,h,d,bs,hs,l,out,ans,layout,series,trail,all⟩ := r
  refine ⟨v,b,t,h,d,bs,hs,l,⟨s.handle,s.top,s.free,s.length,s.clock,s.space,s.answer⟩,
    out,ans,layout,series,trail,ext,f.1.cover,room,balance,work,?_⟩
  intro i le
  obtain ⟨atTime,p⟩ := all i le
  have mem := atTime.operands.room.space
  rw [atTime.step] at mem
  refine ⟨mem,atTime.step,atTime.meter,?_⟩
  have enough := p.overlap
  dsimp only at enough
  rw [Census.footprint] at enough
  exact enough

theorem fromHistory {es : List (Request τ)}
    (f : Engine.Format.Trace w tight a q c es) (r : Census.History w tight a q c es)
    (s : Engine.Format.Fields w q es) : Audit w a q c es := by
  induction es generalizing a q c with
  | nil => exact fromCall f r s
  | cons _ _ ih => exact ⟨fromCall f.1 r.1 s.1,ih f.2 r.2 s.2⟩

/-- Specialize the stream estimate to the initial reply before unfolding any worker. -/
theorem openingBound (w : Params) (q : Reply τ) (m C L : Nat)
    (bound : let u := Online.usage w q []
             u.work + u.disposal ≤ C * L * (m+1) + C * L^3 * ([] : List (Request τ)).length +
               (2*m+3) + 4 * ([] : List (Request τ)).length) :
    q.work + Online.disposal q.server ≤ C * L * (m+1) + (2*m+3) := by
  simpa only [Online.usage, List.length_nil, Nat.mul_zero, Nat.add_zero] using bound

/-- For the fixed controller above and every ordered domain,
positive capacity, initial multiset and legal stream, require exact replies
and two-step reads at every prefix, a physical history, full reclamation
and the aggregate work and peak word bounds of Theorem 1.1. -/
theorem checked :
  ∀ {D : Domain} (n : Nat) (hn : 0 < n)
    (initial : List (Online.Span D)) (changes : List (Online.Request D)),
    initial.length ≤ n →
    Online.Admissible n (Online.initial initial) (Online.initPool initial) changes →
    let params := Eval.byCapacity n hn
    let jobs := Online.initial initial
    let first := Online.start params initial
    let shell := Engine.Format.labeling initial.length
    let bill := Online.usage params first changes
    let counts := Engine.Format.totals params (.start jobs) first shell changes
    let C := 32 * 4096 * 10^18
    let L := n.log2 + 2
    jobs.map Job.key = List.range initial.length ∧
    jobs.map (Online.endpoints (τ := D)) = initial ∧
    Online.Checks params jobs first changes ∧
    Audit params (.start jobs) first shell changes ∧
    Layout.Fixed n ∧ WordLimits params ∧ Registers.span n < 2 ^ Registers.bits n ∧
    first.work + Online.disposal first.server ≤
      C * L * (initial.length + 1) + (2 * initial.length + 3) ∧
    counts.acquired = counts.released + bill.disposal ∧
    counts.steps + 2 * counts.acquired = bill.work + bill.disposal ∧
    bill.work + bill.disposal ≤ C * L * (initial.length + 1) +
      C * L^3 * changes.length + (2 * initial.length + 3) + 4 * changes.length ∧
    bill.peak ≤ 8 * C * n := by
  intro D n hn d es size legal
  obtain ⟨k,p,exactReplies,trace,history,_,fields,fixed,arith,width,balance,work,total,peak⟩ :=
    Census.scheduler n hn d es size legal
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,init,_⟩ :=
    Census.scheduler n hn d [] size (by exact True.intro)
  have first := openingBound (Eval.byCapacity n hn) (Online.start (Eval.byCapacity n hn) d)
    d.length Device.limit (n.log2+2) init
  exact ⟨k,p,exactReplies,fromHistory trace history fields,fixed,
    ⟨arith.shift,fun v p => ⟨arith.fuelBound v p,arith.renew v p⟩,arith.intermediate,
      arith.sums,arith.addressing⟩,width,first,balance,work,total,peak⟩

end Scheduling
