module
public import Reach.HubRun

@[expose] public section

/-! Nested specification of a depth-first walk. The stack implementation below realizes these calls in their listed order, skipping all repeated visits. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

abbrev Info := Nat × Nat × Nat
abbrev Tab := Tree Info
abbrev State := Tab × Nat
abbrev Call := Nat × Nat
abbrev Event := Bool × Nat × Nat × Nat
abbrev Stack := List Event
abbrev Job := State × Stack

variable {S T U : State} {q : Job} {r : Stack}

def has (S : State) (x : Nat) := Wave.marked S.1 x
def new (S T : State) (x : Nat) := ¬has S x ∧ has T x

def note (S : State) (x : Nat) : Info := (S.1.get x).getD (0,0,0)
def par (S : State) (x : Nat) := (note S x).1
def pre (S : State) (x : Nat) := (note S x).2.1
def post (S : State) (x : Nat) := (note S x).2.2

def save (S : State) (x : Nat) (a : Info) : State := (S.1.save (x,a),S.2+1)
def enter (S : State) (p x : Nat) := save S x (p,S.2,S.2)
def leave (S : State) (p x c : Nat) := save S x (p,c,S.2)
def requests (p : Nat) (L : List Nat) : Wave.Arcs := L.map (fun x => (p,x))
def next (E : Wave.Arcs) (x : Nat) := requests x ((group E).bucket x)

theorem next_iff : (p,y) ∈ next E x ↔ p = x ∧ Wave.arc E x y := by
  simp [next,requests,bucket_mem,Wave.arc,eq_comm,and_comm]; grind

inductive Run (E : Wave.Arcs) : State → Wave.Arcs → State → Prop where
  | nil (S : State) : Run E S [] S
  | skip {S : State} {R : Wave.Arcs} {T : State} {p x : Nat} : has S x → Run E S R T → Run E S ((p,x)::R) T
  | take {S : State} {R : Wave.Arcs} {T U : State} {p x : Nat} : ¬has S x → Run E (enter S p x) (next E x) U →
      Run E (leave U p x S.2) R T → Run E S ((p,x)::R) T

def empty : State := (.tip,0)

def request (a : Call) : Event := (true,a.1,a.2,0)
def close (p x c : Nat) : Event := (false,p,x,c)

def openCall (S : State) (p x : Nat) (D : Tree (List Nat)) (r : Stack) : Job :=
  (enter S p x, (requests x (D.bucket x)).map request ++ close p x S.2 :: r)

def step (D : Tree (List Nat)) (q : Job) : Job :=
  match q.2 with
  | [] => q
  | (false,p,x,c)::r => (leave q.1 p x c,r)
  | (true,p,x,_)::r =>
    if (q.1.1.get x).isSome then (q.1,r) else openCall q.1 p x D r

def cost (D : Tree (List Nat)) (q : Job) :=
  match q.2 with
  | (true,_,x,_)::_ => if (q.1.1.get x).isSome then 0 else (D.bucket x).length
  | _ => 0

def cont (q : Job) := !q.2.isEmpty

end Reach.DF
