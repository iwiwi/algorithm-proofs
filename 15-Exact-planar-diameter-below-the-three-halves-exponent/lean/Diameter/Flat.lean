module

public import Diameter.IndexNetwork
public import Diameter.Direct

@[expose] public section

/-!
# Dijkstra on a flat list of arcs

Create one handle per directed arc, including each loop and every
copy of a parallel arc. The last vertex is the source.
-/

namespace Diameter.Search.Flat

open Engine

variable {d : Nat → Int} {n h j : Nat} {xs : List Arc} {a : Arc}

def singles (xs : List Arc) := (xs.map fun e => [e]).toArray

theorem at_block (xs : List Arc) (j : Nat) :
    load (singles xs) j = (xs[j]?.map fun e => [e]).getD [] := by
  simp only [load,singles,Meter.read,List.getElem?_toArray,List.getElem?_map]
  rfl

theorem small (xs : List Arc) (j : Nat) : (load (singles xs) j).length ≤ 1 := by
  rw [at_block]
  cases xs[j]? <;> simp

theorem member : a ∈ load (singles xs) j ↔ xs[j]? = some a := by
  rw [at_block]
  cases xs[j]? <;> simp [eq_comm]

theorem count (xs : List Arc) : Incidence.arcs (singles xs).toList = xs.length := by
  simp only [singles,List.toList_toArray]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Incidence.arcs,ih,List.length_cons,Nat.add_comm]
    rfl

structure Exact (xs : List Arc) (n : Nat) (d : Nat → Int) : Prop where
  zero : d n = 0
  pos : ∀ i, i < n → 0 < d i
  ends : ∀ e ∈ xs, e.src ≤ n ∧ e.dst ≤ n
  lower : ∀ e ∈ xs, d e.dst ≤ d e.src + e.cost
  reaches : ∀ i, i < n → ∃ e ∈ xs, e.dst = i ∧ d e.src < d i ∧ d i = d e.src + e.cost

theorem Exact.labels (p : Exact xs n d) : Labels (load (singles xs)) n d := by
  refine ⟨p.zero,p.pos,fun _ _ m => p.ends _ (List.mem_of_getElem? (member.mp m)),
    fun _ _ m => p.lower _ (List.mem_of_getElem? (member.mp m)),?_⟩
  intro i hi
  obtain ⟨e,u,a,b,c⟩ := p.reaches _ hi
  obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp u
  exact ⟨j,e,member.mpr t,a,fun eq => by rw [eq] at b; omega,c,.inl b⟩

def solve (xs : List Arc) (n h : Nat) : Meter (List Bid) :=
  let blocks := singles xs
  let idx := Incidence.make n blocks
  let z := shortestPaths blocks idx.out n h
  ⟨z.out.labels,3*xs.length+2+idx.work+z.work⟩

theorem solve_spec (p : Exact xs n d) (cap : n < 2^h) (room : xs.length ≤ 2^h) :
    let z := solve xs n h
    (z.out.map Bid.dst).Perm (List.range (n+1)) ∧ (∀ a ∈ z.out, a.cost = d a.dst) ∧
    z.work ≤ (20*h+90)*(xs.length+(n+1)) := by
  have len : (singles xs).size = xs.length := by simp [singles]
  obtain ⟨idx,c,w⟩ := Incidence.make_spec cap
    (a:=singles xs) (by rwa [len]) p.labels.ends
  let L := directLaw h n d (blocks:=singles xs) (m:=1) (fun j _ => small xs j)
  obtain ⟨_,perm,hit,work⟩ := L.run_spec (c:=.empty) idx p.labels (fun _ _ => trivial)
  simp only [free,Nat.add_zero] at work
  rw [count] at c
  rw [len,count] at w
  have rate := Nat.mul_le_mul_left (Law.notifyFee h (directFee 1)) c
  refine ⟨perm,hit,?_⟩
  dsimp only [solve,shortestPaths]
  simp only [Law.charge,Law.notifyFee,directFee,solveFee,Incidence.budget,
    Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm h 2 xs.length] at rate work w ⊢
  omega

end Diameter.Search.Flat
