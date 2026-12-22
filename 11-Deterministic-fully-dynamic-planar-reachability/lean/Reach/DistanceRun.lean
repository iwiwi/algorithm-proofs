module
public import Reach.JointBudget

@[expose] public section

/-! A linear-work, many-source breadth-first search. A pair of lists keeps the current and next levels. No reversal is required. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

abbrev State := Tree Nat × Nat × List Nat × List Nat

def fresh (R : List Nat) : State := (.tip,0,R,[])
def loop (q : State) := !(q.2.2.1.isEmpty && q.2.2.2.isEmpty)

def visit (E : Wave.Arcs) (T : Tree Nat) (i x : Nat) (L M : List Nat) : State :=
  if (T.get x).isSome then (T,i,L,M)
  else (T.save (x,i),i,L,(group E).bucket x ++ M)

def step (E : Wave.Arcs) (q : State) : State :=
  match q.2.2.1 with
  | [] => (q.1,q.2.1+1,q.2.2.2,[])
  | x::L => visit E q.1 q.2.1 x L q.2.2.2

def cost (E : Wave.Arcs) (q : State) :=
  match q.2.2.1 with
  | [] => 0
  | x::_ => if (q.1.get x).isSome then 0 else ((group E).bucket x).length

def rank (E : Wave.Arcs) (q : State) :=
  3*(Wave.active E q.1).length + 2*(q.2.2.1.length+q.2.2.2.length) +
    if q.2.2.1.isEmpty then 1 else 0

theorem decreases (E : Wave.Arcs) (q : State) (h : loop q = true) :
    cost E q + rank E (step E q) < rank E q := by
  obtain ⟨T,i,_|⟨x,L⟩,M⟩ := q
  · have m : M.isEmpty = false := by simpa [loop] using h
    simp [rank,cost,step,m]
  cases e : (T.get x).isSome with
  | true =>
    simp [rank,cost,step,visit,e]
    split <;> omega
  | false =>
    have k := Wave.active_mark E T (x,i) e
    simp only at k
    simp [rank,cost,step,visit,e,bucket_group]
    split <;> omega

def run (E : Wave.Arcs) (q : State) : Tree Nat :=
  if _l : loop q then run E (step E q) else q.1
termination_by rank E q
decreasing_by exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) (decreases E q _l)

def bfs (E : Wave.Arcs) (R : List Nat) := run E (fresh R)
def level (T : Tree Nat) (x : Nat) := (T.get x).getD 0

end Reach.Distance
