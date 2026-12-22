module
public import Reach.Search
public import Reach.Target
public import Reach.Signs

@[expose] public section

/-! Online semantics for checked frontier descriptions. A view contains
physical and summary relations, with the actual query function depending
only on the representatives and the sparse stack-search input. -/
namespace Reach.Online
open Model

structure View (V : Type) where
  W : Type
  I : Type
  eq : DecidableEq W
  repr : V → W
  home : W → V
  terminals : PredV W
  original : I → Rel W
  code : I → Rel W
  support : I → PredV W
  privatePart : I → PredV W
  adj : W → List W
  used : List W

namespace View
variable {V : Type} (v : View V)

structure Valid (G : Rel V) (x y : V) : Prop where
  model : Expansion G (join v.original) v.repr v.home
  physical : Cover v.original v.support v.terminals
  summaries : Cover v.code v.privatePart v.terminals
  exactParts : ∀ i p q, v.terminals p → v.terminals q →
    (Path (v.original i) p q ↔ Path (v.code i) p q)
  first : v.terminals (v.repr x)
  last : v.terminals (v.repr y)
  graph : Search.edge v.adj = join v.code
  listed : ∀ w, v.adj w ≠ [] → w ∈ v.used

def evaluate (x : V) : Search.State v.W :=
  @Search.dfs v.W v.eq v.adj v.used (v.repr x)

def query (x y : V) : Bool := (v.evaluate x).seen (v.repr y)
def scan : Nat := 1 + 2*Search.left v.adj (fun _ => false) v.used

theorem correct {x y : V} {G : Rel V} (h : v.Valid G x y) :
    (v.evaluate x).spent ≤ v.scan ∧ (v.query x y = true ↔ Path G x y) := by
  have k := @Search.correct v.W v.eq v.adj v.used h.listed (v.repr x)
  have path := k.2 (v.repr y)
  rw [h.graph] at path
  exact ⟨k.1,path.trans (Reach.answer h.model h.physical h.summaries h.exactParts x y h.first h.last).symm⟩

end View

variable {n : Nat}

structure Phase (n : Nat) where
  old : Graph n
  added : Graph n
  age : Nat

def Phase.graph (p : Phase n) := add p.old p.added
def beginPhase (G : Graph n) : Phase n := ⟨G,fun _ _ => False,0⟩

def Phase.split (p : Phase n) : Prop := ∀ a b, p.old a b → ¬p.added a b

def advance (p : Phase n) (o : Op n) : Phase n :=
  match o.kind with
  | .ask => p
  | .insert =>
    ⟨p.old,fun x y => p.added x y ∨ (x = o.a ∧ y = o.b ∧ ¬p.old x y),p.age+1⟩
  | .delete =>
    ⟨after p.old {o with kind := .delete},after p.added {o with kind := .delete},p.age+1⟩

def commit (p : Phase n) (o : Op n) (rebuild : Bool) : Phase n :=
  if rebuild then beginPhase (advance p o).graph else advance p o

theorem begin_ok (G : Graph n) : (beginPhase G).graph = G ∧ (beginPhase G).split := by
  refine ⟨?_,fun _ _ _ a => a⟩
  funext a b
  exact or_false (G a b)

theorem advance_graph (p : Phase n) (o : Op n) :
    (advance p o).graph = after p.graph o := by
  funext a b
  apply propext
  cases o with
  | mk kind x y =>
    cases kind <;> simp [Phase.graph,add,advance,after] <;> grind

theorem advance_split {p : Phase n} (h : p.split) (o : Op n) : (advance p o).split := by
  intro a b
  have x := h a b
  cases o with
  | mk kind u v =>
    cases kind <;> simp [advance,after] <;> grind

theorem commit_ok {p : Phase n} (h : p.split) (o : Op n) (r : Bool) :
    (commit p o r).graph = after p.graph o ∧ (commit p o r).split := by
  cases r
  · exact ⟨advance_graph _ _,advance_split h _⟩
  · have b := begin_ok (advance p o).graph
    exact ⟨b.1.trans (advance_graph _ _),b.2⟩

structure State (n : Nat) where
  phase : Phase n
  prepare : Fin n → Fin n → View (Fin n)

def Inv (G : Graph n) (s : State n) : Prop :=
  s.phase.graph = G ∧ s.phase.split ∧
  ∀ x y, (s.prepare x y).Valid s.phase.graph x y

def bit (s : State n) (o : Op n) : Nat :=
  match o.kind with
  | .ask => if (s.prepare o.a o.b).query o.a o.b then 1 else 0
  | _ => 0

/-- A separate obligation for the data-structure implementation is to
produce valid frontier views efficiently. No bit correctness is assumed. -/
def Replace (s : State n) (o : Op n) (s' : State n) :=
  (∃ r, s'.phase = commit s.phase o r) ∧
  ∀ x y, (s'.prepare x y).Valid s'.phase.graph x y

theorem step {G : Graph n} {s s' : State n} {o : Op n}
    (h : Inv G s) (r : Replace s o s') :
    Model.answer G o (bit s o) ∧ Inv (after G o) s' := by
  obtain ⟨rfl,split,views⟩ := h
  obtain ⟨⟨r,eq⟩,valid⟩ := r
  have k := commit_ok split o r
  rw [←eq] at k
  refine ⟨?_,k.1,k.2,valid⟩
  intro ask
  have eq := (View.correct _ (views o.a o.b)).2
  unfold bit
  rw [ask]
  simp only
  split <;> simp_all

def applyAll (G : Graph n) : List (Op n) → Graph n
  | [] => G
  | o :: L => applyAll (after G o) L

inductive Trace : State n → List (Op n) → List Nat → State n → Prop
  | nil (s) : Trace s [] [] s
  | cons {s t u o ops bits} : Replace s o t → Trace t ops bits u →
    Trace s (o::ops) (bit s o :: bits) u

inductive Correct : Graph n → List (Op n) → List Nat → Prop
  | nil (G) : Correct G [] []
  | cons {G o b ops bits} : Model.answer G o b → Correct (after G o) ops bits →
    Correct G (o::ops) (b::bits)

theorem stream {s t : State n} {G : Graph n} {ops : List (Op n)} {bits : List Nat}
    (h : Inv G s) (trace : Trace s ops bits t) :
    Correct G ops bits ∧ Inv (applyAll G ops) t := by
  induction trace generalizing G with
  | nil => exact ⟨.nil _,h⟩
  | cons a _ ih =>
    obtain ⟨exactBit,next⟩ := step h a
    obtain ⟨good,last⟩ := ih next
    exact ⟨.cons exactBit good,last⟩

end Reach.Online
