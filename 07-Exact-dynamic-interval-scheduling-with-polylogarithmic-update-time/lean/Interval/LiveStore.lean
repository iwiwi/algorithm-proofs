module

public import Interval.LiveThrottle

@[expose] public section

namespace Interval.Live
open Direct
variable {τ : Domain}


/-- Use enough address bits for [0,n), even if the caller supplied
a much larger upper bound. -/
def effective (w : Params) : Params :=
  ⟨w.n,min w.w (w.n.log2+1),w.pos,by
    rcases Nat.le_total w.w (w.n.log2+1) with le|le
    · rw [Nat.min_eq_left le]; exact w.fits
    · rw [Nat.min_eq_right le]; exact Nat.le_of_lt Nat.lt_log2_self⟩

theorem effective_ok (w : Params) : Narrow (effective w) ∧ line (effective w) ≤ line w := by
  have p := Nat.log2_self_le (Nat.ne_of_gt w.pos)
  have q := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.min_le_right w.w (w.n.log2+1))
  rw [Nat.pow_succ 2 w.n.log2] at q
  unfold Narrow line
  simp only [effective]
  omega

theorem narrow_line {w : Params} (h : Narrow w) : line w ≤ 2*w.n :=
  Nat.le_trans (Nat.lt_two_pow_self (n:=w.w)) h

/-- A live semi-space starts with seed charged units and grows by
delta units. Clearing an arena is a reset of its allocation cursor. -/
structure Store (τ : Domain) where
  core : Core τ
  age : Nat
  seed : Nat
  delta : Nat
  cached : Nat

def capacity (w : Params) := 1+stackCap w

def Store.live (s : Store τ) := s.seed+s.delta

/-- Reservation for spatial nodes, raw slots, comparison-list work
space, bounded control stacks and counters, outside the frame arena. -/
def outside (w : Params) := 1024*(w.n+1)+128*2^w.w+1024*line w

def words (w : Params) (arena temp : Nat) := 4096*(arena+temp+outside w)

def timeOut (w : Params) (s : Core τ) := 4+2*line w+reportCost s.frames

def finishResult (w : Params) (core : Core τ) (age seed delta work arena temp : Nat) :
    Result (Store τ) :=
  let count := report core.frames
  ⟨⟨core,age,seed,delta,count⟩,count,work+timeOut w core,words w arena temp⟩

def openStore (w : Params) (xs : Pool τ.T) : Result (Store τ) :=
  let v := beginEpoch w xs
  finishResult w v.core 0 v.heap 0 v.work v.heap v.temp

def close (w : Params) (s : Store τ) (v : Transaction τ) : Result (Store τ) :=
  let age := s.age+1
  let delta := s.delta+v.heap
  let old := s.live+v.heap
  if age < w.n then
    if delta < capacity w then
      finishResult w v.core age s.seed delta v.work old v.temp
    else
      let u := refresh v.core
      finishResult w u.core age u.heap 0 (v.work+u.work) (old+u.heap) (max v.temp u.temp)
  else
    let u := reset w v.core
    finishResult w u.core 0 u.heap 0 (v.work+u.work) (old+u.heap) (max v.temp u.temp)

def advance (w : Params) (s : Store τ) (e : Edit τ.T) :=
  close w s (stage w s.core e)

def scheduler (τ : Domain) : Machine (Store τ) τ.T where
  init w xs := openStore (effective w) xs
  step w s e := advance (effective w) s e

def read (s : Store τ) : Nat := s.cached

def K : Nat := 1000000000000000000

theorem words_le {w : Params} (tight : Narrow w) {heap temp : Nat}
    (arena : heap ≤ 5*capacity w) (tmp : temp ≤ 9*w.n) :
    words w heap temp ≤ K*w.n := by
  have := narrow_line tight
  have := w.pos
  unfold Narrow at tight
  unfold capacity stackCap at arena
  unfold words outside K
  omega

theorem Active.time_out {w : Params} {X : Times τ} {age c : Nat} {xs : Pool τ.T}
    {u : Core τ} (a : Active w X age u xs c) (world : World w X) (ageLe : age ≤ w.n) :
    timeOut w u ≤ block w := by
  obtain ⟨_,_,chain,_⟩ := a.ledger
  have := chain.report_time world (a.short ageLe)
  have pos : 1 ≤ line w := Nat.succ_pos _
  unfold timeOut block
  omega

end Interval.Live
