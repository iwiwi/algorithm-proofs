module
public import Reach.BestEntry
public import Reach.ArrayLoad

@[expose] public section

/-! Group candidate points once. Each key stores one best eligible witness, not a list that a query would have to scan. -/
namespace Reach.Range
open Alg Word
variable {I J X Y Z : Type} {Γ : Env I} {P : X → Y → Prop} {h : Y → Nat} {B i j : Nat}
  {x : X} {y z : Y} {L R : List Y}

def enter (b : Bool) (h : Y → Nat) (T : Tree Y) (z : Nat × Y) :=
  T.set z.1 (best b h (T.get z.1) (some z.2))

def fill (b : Bool) (h : Y → Nat) (L : List (Nat × Y)) := L.foldl (enter b h) .tip

def lookup (b : Bool) (h : Y → Nat) (T : Tree Y) (K : List Nat) :=
  (K.map T.get).foldl (best b h) none

def emit (l : Y → List Nat) (y : Y) := (l y).map (fun i => (i,y))

def index [Store X] [Store Y] (D : Covering X Y P) (b : Bool) (h : Y → Nat) (L : List Y) :=
  fill b h (L.flatMap (emit D.right))

def seek [Store X] [Store Y] (D : Covering X Y P) (b : Bool) (h : Y → Nat) (T : Tree Y) (x : X) :=
  lookup b h T (D.left x)

variable {b : Bool} {T : Tree Y} {K : List Nat}

theorem fill_at (b : Bool) (h : Y → Nat) (L : List (Nat × Y)) (i : Nat) :
    Top b h (fun y => (i,y) ∈ L) ((fill b h L).get i) := by
  induction L using Word.backInd with
  | nil =>
    rw [fill,List.foldl_nil,Tree.tip_get]; exact fun _ h => nomatch h
  | append_singleton L z ih =>
    rw [fill,List.foldl_append,List.foldl_cons,List.foldl_nil,enter,Tree.get_set]
    by_cases e : z.1=i
    · subst i
      rw [ite_eq_left rfl]
      exact (ih.union (Top.one b h z.2)).ext (by
        intro y; simp only [List.mem_append,List.mem_singleton]; grind)
    rw [ite_eq_right e]
    exact ih.ext (by intro y; simp only [List.mem_append,List.mem_singleton]; grind)

theorem lookup_at (b : Bool) (h : Y → Nat) {A : Nat → PredV Y}
    (s : ∀ i, Top b h (A i) (T.get i)) (K : List Nat) :
    Top b h (fun y => ∃ i ∈ K, A i y) (lookup b h T K) := by
  induction K using Word.backInd with
  | nil => exact by simp [lookup,Top]
  | append_singleton l i ih =>
    rw [lookup,List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,List.foldl_nil]
    exact (ih.union (s i)).ext (by intro y; simp [or_and_right,exists_or])

theorem emit_mem {l : Y → List Nat} :
    (i,y) ∈ L.flatMap (emit l) ↔ y ∈ L ∧ i ∈ l y := by
  simp [emit]; grind

theorem seek_spec [Store X] [Store Y] (D : Covering X Y P) (b : Bool) (h : Y → Nat)
    (L : List Y) (x : X) : Top b h (fun y => y ∈ L ∧ P x y) (seek D b h (index D b h L) x) := by
  apply (lookup_at b h (fill_at b h (L.flatMap (emit D.right))) (D.left x)).ext
  intro y
  simp only [emit_mem,D.ok]
  grind

end Reach.Range
