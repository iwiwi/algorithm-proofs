module
public import Reach.Wiring
public import Reach.Search

@[expose] public section

/-! Compute a binary trail in the auxiliary multigraph. Stack entries
carry persistent XOR sets. On first discovery the incoming edge extends
a simple path. A stale entry is discarded before its set is inspected. -/
namespace Reach.Trail
open Flux
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {d : Ends V E} {L : List E} {r t : V}

abbrev Row (V E : Type) := V → List (E × V)

def rows (d : Ends V E) : List E → Row V E
  | [] => fun _ => []
  | e::l =>
    let old := rows d l
    let a := (d e).1
    let b := (d e).2
    fun x => (if a = x then [(e,b)] else []) ++
      (if b = x then [(e,a)] else []) ++ old x

omit [DecidableEq E] in
theorem row_mem (d : Ends V E) (l : List E) (x y : V) (e : E) :
    (e,y) ∈ rows d l x ↔ e ∈ l ∧ joins d e x y := by
  induction l with
  | nil => simp [rows]
  | cons a l ih =>
    rw [rows,List.mem_append,List.mem_append,ih,List.mem_cons]
    simp only [joins,Prod.ext_iff]
    split <;> split <;> simp <;> grind

def remain (d : Ends V E) (s : Signal V) : List E → Nat
  | [] => 0
  | e::l => (if s (d e).1 then 0 else 1) +
      (if s (d e).2 then 0 else 1) + remain d s l

omit [DecidableEq V] [DecidableEq E] in
theorem total (d : Ends V E) (l : List E) : remain d zero l = 2*l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [remain,ih,List.length_cons]; simp [zero]; omega

omit [DecidableEq E] in
theorem drop (d : Ends V E) (l : List E) (s : Signal V) (x : V) (h : s x = false) :
    remain d (Search.set s x) l + (rows d l x).length = remain d s l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [remain,remain,rows,List.length_append,List.length_append]
    by_cases a : (d e).1 = x <;> by_cases b : (d e).2 = x <;>
      simp [Search.set,a,b,h] at * <;> omega

structure State (V E : Type) where
  todo : List (V × Signal E)
  seen : Signal V
  result : Signal E
  work : Nat

def start (r : V) : State V E := ⟨[(r,zero)],zero,zero,0⟩
def push (s : Signal E) (a : E × V) := (a.2,plus s (unit a.1))
def step (A : Row V E) (t : V) (u : State V E) : State V E :=
  match u.todo with
  | [] => u
  | (x,s)::l =>
    if u.seen x then ⟨l,u.seen,u.result,u.work+1⟩ else
      ⟨(A x).map (push s) ++ l,Search.set u.seen x,
       if x = t then s else u.result,u.work+1+(A x).length⟩

def run (A : Row V E) (t : V) : Nat → State V E → State V E
  | 0,u => u
  | i+1,u => run A t i (step A t u)

def forget (u : State V E) : Search.State V :=
  ⟨u.todo.map Prod.fst,u.seen,u.work⟩
def adj (A : Row V E) (x : V) := (A x).map Prod.snd

theorem erase (A : Row V E) (t : V) (u : State V E) :
    forget (step A t u) = Search.pop (adj A) (forget u) := by
  rcases u with ⟨(_|⟨⟨x,s⟩,l⟩),f,q,k⟩
  · rfl
  cases h : f x <;> simp [forget,step,Search.pop,h,adj,Function.comp_def,push]

structure Good (d : Ends V E) (l : List E) (r t : V) (u : State V E) : Prop where
  walk : Search.Inv (adj (rows d l)) r (forget u)
  found : u.seen t = true → Binary d l r t u.result
  stack : ∀ x s, (x,s) ∈ u.todo → u.seen x = false →
    Binary d l r x s ∧ within d (fun y => u.seen y = true ∨ y = x) s

variable {u : State V E}

omit [DecidableEq E] in
theorem initial (d : Ends V E) (l : List E) (r t : V) : Good d l r t (start r) := by
  refine ⟨Search.initial _ _,by simp [start,zero],?_⟩
  intro x s m _
  simp only [start,List.mem_singleton,Prod.mk.injEq] at m
  obtain ⟨rfl,rfl⟩ := m
  refine ⟨⟨?_,by simp [zero],?_,by simp⟩,by simp [within,useAt,zero]⟩
  · rw [no_flow _ _ zero (fun _ _ => rfl),plus_self]
  · exact fun _ _ _ => .inl (by simp [useAt,zero])

theorem progress (nd : L.Nodup) (h : Good d L r t u) :
    Good d L r t (step (rows d L) t u) := by
  have walk := h.walk.progress
  rw [← erase _ t] at walk
  rcases u with ⟨(_|⟨⟨x,s⟩,l⟩),f,q,k⟩
  · exact h
  cases hx : f x with
  | true =>
    refine ⟨walk,?_,?_⟩
    · simpa [step,hx] using h.found
    simp only [step,hx,ite_true]
    exact fun y w m => h.stack y w (List.mem_cons_of_mem _ m)
  | false =>
    obtain ⟨b,a⟩ := h.stack x s (.head _) hx
    refine ⟨walk,?_,?_⟩
    · by_cases same : x = t
      · subst t; simpa [step,hx,Search.set] using b
      simpa [step,hx,Search.set,same,Ne.symm same] using h.found
    simp only [step,hx,Bool.false_eq_true,ite_false,List.mem_append]
    intro y w m off
    have eq : ∀ z, Search.set f x z = true ↔ f z = true ∨ z = x := by
      intro z; simp [Search.set]; grind
    rcases m with hit|old
    · obtain ⟨⟨e,v⟩,row,eq'⟩ := List.mem_map.mp hit
      change (v,plus s (unit e)) = (y,w) at eq'
      cases eq'
      obtain ⟨m,j⟩ := (row_mem _ _ _ _ _).mp row
      have used : within d (fun z => Search.set f x z = true) s :=
        fun z e k => (eq z).mpr (a z e k)
      exact b.increase used nd m j ((eq x).mpr (.inr rfl)) (by simp [off])
    · have miss : f y = false := by
        cases v : f y
        · rfl
        exact ((eq y).mpr (.inl v)).symm.trans off
      obtain ⟨g,z⟩ := h.stack y w (List.mem_cons_of_mem _ old) miss
      exact ⟨g,fun v e k => (z v e k).imp_left (fun a => (eq v).mpr (.inl a))⟩

def potential (d : Ends V E) (l : List E) (u : State V E) :=
  u.todo.length + 2*remain d u.seen l

theorem finish (nd : L.Nodup) (h : Good d L r t u) (n : Nat) (fuel : potential d L u ≤ n) :
    let v := run (rows d L) t n u
    Good d L r t v ∧ v.todo = [] ∧ v.work ≤ potential d L u + u.work := by
  induction n generalizing u with
  | zero =>
    refine ⟨h,List.length_eq_zero_iff.mp ?_,Nat.le_add_left _ _⟩
    change u.todo.length = 0; unfold potential at fuel; omega
  | succ n ih =>
    have z := progress nd h
    let v := step (rows d L) t u
    have cost : potential d L v + v.work ≤ potential d L u + u.work ∧
        (u.todo ≠ [] → potential d L v < potential d L u) := by
      unfold v
      rcases u with ⟨(_|⟨⟨x,s⟩,l⟩),f,q,k⟩
      · simp [step]
      cases g : f x
      · have := drop d L f x g
        simp [potential,step,g]; omega
      simp [potential,step,g]; omega
    by_cases empty : u.todo = []
    · have fixed : ∀ k, run (rows d L) t k u = u := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simpa [run,step,empty] using ih
      dsimp only; rw [fixed]; exact ⟨h,empty,Nat.le_add_left _ _⟩
    have := cost.2 empty
    obtain ⟨p,q,bill⟩ := ih z (show potential d L v ≤ n by omega)
    exact ⟨p,q,Nat.le_trans bill cost.1⟩

def search (d : Ends V E) (l : List E) (r t : V) :=
  run (rows d l) t (1+4*l.length) (start r)

theorem correct (nd : L.Nodup) (path : Path (whole d L) r t) :
    let v := search d L r t
    Binary d L r t v.result ∧ v.work ≤ 1+4*L.length := by
  have init : potential d L (start r) = 1+4*L.length := by
    simp [potential,start,total]; omega
  obtain ⟨h,empty,bill⟩ := finish nd (initial d L r t) _ (Nat.le_of_eq init)
  rw [init] at bill
  have done (x) (p : Search.inPlay (forget (search d L r t)) x) :
      (search d L r t).seen x = true :=
    p.resolve_right (by change (search d L r t).todo = [] at empty; simp [forget,empty])
  have marked (x) (p : Path (whole d L) r x) : (search d L r t).seen x = true := by
    induction p with
    | nil => exact done _ h.walk.self
    | @step a b _ edge ih =>
      obtain ⟨e,m,j⟩ := edge
      exact done _ (h.walk.border a b ih
        (List.mem_map.mpr ⟨(e,b),(row_mem _ _ _ _ _).mpr ⟨m,j⟩,rfl⟩))
  exact ⟨h.found (marked t path),bill⟩

end Reach.Trail
