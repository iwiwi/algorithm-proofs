module

public import Interval.CollectRuns

@[expose] public section

/-!
The collection ledger. New page allocations can be strictly less than
the bulk work. Test the threshold only after the entire edit. The live
arena, all temporary copies and the compacted arena can coexist.
-/
namespace Interval.Retention

def factor := 503316480

def BoundedPass (n w : Nat) : Prop :=
  ∃ m a b s x y i j, PatchTree m a b s x i ∧ m ≤ 2*n ∧ a ≤ 2*n ∧
    Pass n n y j ∧ w = i+j

variable {n q w : Nat}

theorem BoundedPass.bound (p : BoundedPass n w) : w ≤ factor*n := by
  obtain ⟨_,_,_,_,_,_,_,_,h,u,v,g,rfl⟩ := p
  exact bulk_pass_linear h u v g

theorem pass_sum {xs : List Nat} (h : ∀ i ∈ xs, BoundedPass n i) :
    xs.sum ≤ xs.length * (factor*n) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..)).bound
      (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

structure Arena where
  initial : Nat
  since : Nat

def Arena.Good (n : Nat) (s : Arena) := s.initial ≤ factor*n ∧ s.since < n

structure Request where
  passes : List Nat
  cells : Nat
  fresh : Nat
  rollover : Bool

/-- On a reset a new epoch is a required direct pass. Otherwise
'fresh' is the collection cost if triggered, which is paid from
the allocation counter. -/
def Request.Valid (n q : Nat) (e : Request) : Prop :=
  (∀ i ∈ e.passes, BoundedPass n i) ∧ e.passes.length ≤ q ∧
  e.cells ≤ e.passes.sum ∧ BoundedPass n e.fresh

def Request.direct (e : Request) :=
  e.passes.sum + if e.rollover then e.fresh else 0

structure Round where
  work : Nat
  peak : Nat
  state : Arena

def serve (n : Nat) (s : Arena) (e : Request) : Round :=
  let new := s.since+e.cells
  let old := s.initial+new
  if e.rollover = true ∨ n ≤ new then
    ⟨e.passes.sum+e.fresh, old+e.fresh, ⟨e.fresh,0⟩⟩
  else
    ⟨e.passes.sum, old, ⟨s.initial,new⟩⟩

def limit (n q : Nat) := (q+2)*(factor*n)+n

theorem round_bound {e : Request} {s : Arena} (good : Arena.Good n s)
    (ok : Request.Valid n q e) :
    let r := serve n s e
    Arena.Good n r.state ∧ r.peak ≤ limit n q ∧
    r.work + factor*r.state.since ≤ (factor+1)*e.direct + factor*s.since := by
  obtain ⟨a,b⟩ := good
  obtain ⟨h,num,cells,f⟩ := ok
  have sum := Nat.le_trans (pass_sum h) (Nat.mul_le_mul_right (factor*n) num)
  have fresh := f.bound
  rw [serve]
  simp only [limit,Nat.add_mul,Arena.Good,Request.direct]
  split
  next reset =>
    dsimp only
    rcases reset with roll|large
    · rw [ite_eq_left roll]
      unfold factor at *
      omega
    · split <;> unfold factor at * <;> omega
  next ordinary =>
    dsimp only
    have no := not_or.mp ordinary
    rw [ite_eq_right no.1]
    unfold factor at *
    omega

def sequence (n : Nat) : Arena → List Request → Round
  | s, [] => ⟨0,s.initial+s.since,s⟩
  | s, e::es =>
    let r := serve n s e
    let t := sequence n r.state es
    ⟨r.work+t.work,max r.peak t.peak,t.state⟩

theorem collection_bound {s : Arena} {es : List Request}
    (good : Arena.Good n s) (ok : ∀ e ∈ es, Request.Valid n q e) :
    let z := sequence n s es
    z.peak ≤ limit n q ∧ z.work+factor*z.state.since ≤
      (factor+1)*(es.map Request.direct).sum + factor*s.since := by
  induction es generalizing s with
  | nil =>
    obtain ⟨u,v⟩ := good
    simp only [sequence,limit,Nat.add_mul,List.map_nil,List.sum_nil,Nat.mul_zero,
      Nat.zero_add]
    omega
  | cons e es ih =>
    obtain ⟨g,p,t⟩ := round_bound good (ok _ (List.mem_cons_self ..))
    obtain ⟨peak,work⟩ := ih g (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    simp only [sequence,List.map_cons,List.sum_cons,Nat.mul_add (factor+1)]
    omega

/-- All finite prefixes, including unfinished periods between
collections. The direct time includes any forced fresh epoch. -/
theorem fresh_arena {es : List Request} (pos : 0 < n)
    (opening : BoundedPass n w) (ok : ∀ e ∈ es, Request.Valid n q e) :
    let z := sequence n ⟨w,0⟩ es
    z.peak ≤ (q+2)*(503316480*n)+n ∧
    w+z.work ≤ w+503316481*(es.map Request.direct).sum := by
  obtain ⟨peak,work⟩ := collection_bound (s := ⟨w,0⟩) ⟨opening.bound,pos⟩ ok
  refine ⟨peak, Nat.add_le_add_left ?_ w⟩
  dsimp only at work
  unfold factor at work
  omega

end Interval.Retention
