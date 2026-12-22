module
public import Reach.LoadArcs

@[expose] public section

/-! Stack search in priority order. Each vertex receives the
smallest index of a starting vertex with a path to it. -/
namespace Reach.Brush
open Search
variable {V : Type} [DecidableEq V] {U : List V} {adj : V → List V}
  {starts L : List (Nat × V)} {i j k : Nat} {x y : V}

structure Stack (V : Type) where
  pending : List (Nat × V)
  owner : V → Option Nat
  spent : Nat

variable {s : Stack V}

def initial (starts : List (Nat × V)) : Stack V := ⟨starts,fun _ => none,0⟩

def paint (f : V → Option Nat) (x : V) (i : Nat) :=
  fun y => if y = x then some i else f y

def step (adj : V → List V) (s : Stack V) : Stack V :=
  match s.pending with
  | [] => s
  | (i,x)::L =>
    match s.owner x with
    | some _ => ⟨L,s.owner,s.spent+1⟩
    | none =>
      let next := (adj x).map fun v => (i,v)
      ⟨next ++ L,paint s.owner x i,s.spent+1+(adj x).length⟩

def drive (adj : V → List V) : Nat → Stack V → Stack V
  | 0, s => s
  | k+1,s =>
    match s.pending with
    | [] => s
    | _::_ => drive adj k (step adj s)

def forget (s : Stack V) : Search.State V :=
  ⟨s.pending.map Prod.snd,fun x => (s.owner x).isSome,s.spent⟩

theorem erase (adj : V → List V) (s : Stack V) :
    forget (step adj s) = pop adj (forget s) := by
  rcases s with ⟨(_|⟨⟨i,x⟩,L⟩),f,t⟩
  · rfl
  cases o : f x with
  | some j => simp [forget,step,pop,o]
  | none =>
    have e : (fun y => (paint f x i y).isSome) =
        Search.set (fun v => (f v).isSome) x := by
      funext v; by_cases g : v = x <;> simp [g,paint,Search.set]
    simp [forget,step,pop,o,e,Function.comp_def]

theorem budget (all : ∀ v, adj v ≠ [] → v ∈ U) (s : Stack V) :
    let f := step adj s
    energy adj U (forget f) + f.spent ≤ energy adj U (forget s) + s.spent ∧
    (s.pending ≠ [] → energy adj U (forget f) < energy adj U (forget s)) := by
  have h := step_cost adj U all (forget s)
  dsimp only at *
  rw [← erase] at h
  exact ⟨h.1,fun b => h.2 (by simp [forget,b])⟩

def run (adj : V → List V) (M : Nat) (starts : List (Nat × V)) :=
  drive adj (starts.length+2*M) (initial starts)

end Reach.Brush
