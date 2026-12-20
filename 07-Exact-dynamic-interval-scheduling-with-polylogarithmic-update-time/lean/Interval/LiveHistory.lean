module

public import Interval.LiveLifetime

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
open OrderedKeys (Token Tree)
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {w : Params} {s : Store τ} {v : Transaction τ}
  {cap : Room} {r : Result (Store τ)}

/-- Counting the actual number of cells, padded to 128 words per
record. The other two reservations are for page scratch and all
non-arena data, respectively. -/
def Cycle.occupied (c : Cycle h w v cap r) :=
  128*c.high + 2048*cap.arena + 4096*(cap.temp+outside w)

theorem Cycle.bounded (c : Cycle h w v cap r) : c.occupied ≤ r.peak := by
  rw [c.peak]
  have := c.room
  unfold occupied high words
  omega

/-- Folded statistics, no stored history. The initial and final heap
sizes are included so that release may be charged even cell by cell. -/
structure Totals where
  ticks : Nat
  writes : Nat
  drops : Nat
  remains : Nat
  peak : Nat

def Cycle.bill (c : Cycle h w v cap r) : Totals :=
  ⟨r.work,c.writes,c.freed,c.final.cells.length,c.occupied⟩

def Totals.thenDo (a b : Totals) : Totals :=
  ⟨a.ticks+b.ticks,a.writes+b.writes,a.drops+b.drops,b.remains,max a.peak b.peak⟩

def Totals.OK (a : Totals) (begin budget limit : Nat) : Prop :=
  a.ticks ≤ budget ∧ a.peak ≤ limit ∧ a.writes ≤ 10*a.ticks ∧
    begin+a.writes = a.remains + a.drops

theorem Cycle.ok (c : Cycle h w v cap r) {limit budget : Nat}
    (time : r.work ≤ budget) (space : r.peak ≤ limit) :
    c.bill.OK h.length budget limit :=
  ⟨time,Nat.le_trans c.bounded space,c.conservation.2,c.conservation.1⟩

theorem Totals.next {a b : Totals} {begin limit budget : Nat}
    (x : a.OK begin budget limit) (y : b.OK a.remains (budget-a.ticks) limit) :
    (a.thenDo b).OK begin budget limit := by
  simp only [OK,thenDo] at *
  omega

def history {h : Heap τ} {v : Transaction τ} {cap : Room} {r : Result (Store τ)}
    (w : Params) (c : Cycle h (effective w) v cap r) (es : List (Edit τ.T)) : Totals :=
  match es with
  | [] => c.bill
  | e::tail => c.bill.thenDo (history w (step (effective w) c.final e) tail)

def record (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T)) :=
  history w (init (effective w) xs) es

theorem history_ok {xs : Pool τ.T} {limit budget : Nat}
    (c : Cycle h (effective w) v cap r) (es : List (Edit τ.T))
    (evidence : answerChecks (scheduler τ) w limit xs r budget es) :
    (history w c es).OK h.length budget limit := by
  induction es generalizing xs h r v cap budget with
  | nil => exact c.ok evidence.2.2 evidence.2.1
  | cons e es ih =>
    obtain ⟨_,bound,cost,rest⟩ := evidence
    rw [history]
    exact Totals.next (c.ok cost bound) (ih (step (effective w) c.final e) rest)

def budget (w : Params) (m edits : Nat) :=
  K*(w.w+1)*(m+1) + K*(w.w+1)^3*edits

theorem live_history (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : OrderedKeys.LegalStream w.n xs es) :
    let a := record w xs es
    a.OK 0 (budget w xs.length es.length) (K*w.n) ∧
    a.ticks+a.writes+a.drops+a.remains ≤ 21*budget w xs.length es.length ∧
    Cached w xs ((scheduler τ).init w xs) es := by
  obtain ⟨checked,cache⟩ := trace_ok w xs es valid legal
  have ok : (record w xs es).OK 0 (budget w xs.length es.length) (K*w.n) :=
    history_ok (init (effective w) xs) es checked
  refine ⟨ok,?_,cache⟩
  unfold Totals.OK at ok
  omega

end RAM
end Interval.Live
