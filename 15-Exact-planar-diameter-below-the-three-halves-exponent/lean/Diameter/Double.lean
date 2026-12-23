module

public import Diameter.Layer

@[expose] public section

/-!
# Pointer doubling among the new tails

At the start of a layer take one new step and skip all older layers.
At stage i the stored jump either stops outside the new layer or
contains at least two to the i original edges.
-/

namespace Diameter.Climb
open Planar.QCircuit

variable {V D : Type} {A : Layout V D} {t : A.Tree}
  {K : V → Nat} {k b i : Nat} {x y : V} {p : Jump V}
  {old xs : List (Link V)} {ls : List (Layer V)} {T : Layer V}

def Actual (t : A.Tree) (xs : List (Link V)) :=
  ∀ x y, (x,y) ∈ xs → x ≠ t.root ∧ t.parent x = y

structure Reaches (t : A.Tree) (old xs : List (Link V))
    (b i : Nat) (x : V) (p : Jump V) : Prop where
  here : Assigned xs x
  path : Valid t x p
  short : p.path.height ≤ b
  outside : ¬Assigned old p.dest
  far : 2^i ≤ p.len ∨ ¬Assigned xs p.dest

def Stage (K : V → Nat) (t : A.Tree) (old xs : List (Link V)) (b i : Nat) (s : Layer V) :=
  ∀ x, match (fetch K s x).out with
    | none => ¬Assigned xs x
    | some p => Reaches t old xs b i x p

def start (K : V → Nat) (ls : List (Layer V)) (_ y : V) : Meter (Jump V) :=
  let q := resolve K ls y
  ⟨join (step y) q.out,q.work+1⟩

def twice (K : V → Nat) (T : Layer V) (x _ : V) : Meter (Jump V) :=
  let p := fetch K T x
  (follow K T (p.out.getD (stay x))).add (p.work+1)

theorem stage (key : Keys K k) {f : V → V → Meter (Jump V)}
    (ok : ∀ x y, (x,y) ∈ xs → Reaches t old xs b i x (f x y).out) :
    Stage K t old xs b i (store K f xs).out := by
  intro x
  have h := store_spec key xs f x
  cases e : (fetch K (store K f xs).out x).out with
  | none => rwa [e] at h
  | some p =>
    rw [e] at h
    obtain ⟨y,m,rfl⟩ := h
    exact ok x y m

theorem start_ok (key : Keys K k) (closed : Closed K t old ls b) (now : Actual t xs) :
    Stage K t old xs (b+1) 0 (store K (start K ls) xs).out := by
  apply stage key
  intro x y m
  obtain ⟨ne,par⟩ := now _ _ m
  have := closed.short y
  exact ⟨⟨_,m⟩,(Valid.direct t ne par).concat (closed.path y),
    by simp only [start,join,step,Route.height]; omega,closed.stop y,
    .inl (by simp [start,step,join])⟩

theorem twice_ok (key : Keys K k) (st : Stage K t old xs b i T) :
    Stage K t old xs (b+1) (i+1) (store K (twice K T) xs).out := by
  apply stage key
  intro x y m
  have a := st x
  simp only [twice,Meter.add_out]
  cases e : (fetch K T x).out with
  | none =>
    rw [e] at a
    exact (a ⟨_,m⟩).elim
  | some p =>
    rw [e] at a
    change Reaches t old xs b i x p at a
    have c := st p.dest
    simp only [Option.getD_some,follow]
    cases h : (fetch K T p.dest).out with
    | none =>
      rw [h] at c
      exact ⟨a.here,a.path,Nat.le_succ_of_le a.short,a.outside,.inr c⟩
    | some q =>
      rw [h] at c
      change Reaches t old xs b i p.dest q at c
      refine ⟨a.here,a.path.concat c.path,?_,c.outside,?_⟩
      · have := a.short
        have := c.short
        simp only [join,Route.height]
        omega
      rcases c.far with long|no
      · have := a.far.resolve_right (fun h => h c.here)
        left
        simp only [join,Nat.pow_succ]
        omega
      exact .inr no

theorem twice_cost (key : Keys K k) (s : Layer V) (x y : V) :
    (twice K s x y).work ≤ 2*k+4 := by
  have := follow_cost key s ((fetch K s x).out.getD (stay x))
  have a : (fetch K s x).work ≤ k+1 := s.key_cost (key.size x)
  simp only [twice,Meter.add_work]
  omega

theorem Stage.finish (closed : Closed K t old ls b) {b₁ : Nat} (le : b ≤ b₁)
    (st : Stage K t old xs b₁ i T) (cap : ∀ x, t.depth x < 2^i) :
    Closed K t (old++xs) (T::ls) (b₁+1) := by
  have reach (x) : Valid t x (resolve K (T::ls) x).out ∧
      (resolve K (T::ls) x).out.path.height ≤ b₁+1 ∧
      ¬Assigned (old++xs) (resolve K (T::ls) x).out.dest := by
    let y := (resolve K ls x).out
    have a := closed.path x
    have c := closed.short x
    have last := st y.dest
    simp only [resolve,Meter.next_out,follow]
    cases e : (fetch K T (resolve K ls x).out.dest).out with
    | none =>
      change (fetch K T y.dest).out = none at e
      rw [e] at last
      exact ⟨a,by simp only; omega,fun h => (assigned_append.mp h).elim (closed.stop x) last⟩
    | some p =>
      change (fetch K T y.dest).out = some p at e
      rw [e] at last
      change Reaches t old xs b₁ i y.dest p at last
      have small := last.short
      have len := last.path.length_le
      have bound := cap y.dest
      have no := last.far.resolve_left (by omega)
      exact ⟨a.concat last.path,by simp only [join,Route.height]; omega,
        fun h => (assigned_append.mp h).elim last.outside no⟩
  refine ⟨fun x => (reach x).1,fun x => (reach x).2.1,fun x => (reach x).2.2,?_⟩
  intro x notAssigned
  have both := not_or.mp (fun a => notAssigned (assigned_append.mpr a))
  have atX := st x
  simp only [resolve,Meter.next_out,follow,closed.empty x both.1,stay]
  cases e : (fetch K T x).out with
  | none => rfl
  | some p =>
    rw [e] at atX
    change Reaches t old xs b₁ i x p at atX
    exact (both.2 atX.here).elim

end Diameter.Climb
