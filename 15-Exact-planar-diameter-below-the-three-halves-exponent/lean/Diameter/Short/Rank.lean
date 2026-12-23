module

public import Diameter.Short.Dictionary
public import Diameter.MapList

@[expose] public section

/-!
# Sums by rank in a sorted occurrence list
-/

namespace Diameter.Short

open Meter

variable {X : Type} {n k b : Nat} {xs ys : List X} {is : List Nat}

/-- Evaluate and sum, including both the scan and all function calls. -/
def addUp (f : X → Meter Int) : List X → Meter Int
  | [] => ⟨0,1⟩
  | x :: l =>
    let a := f x
    let t := addUp f l
    ⟨a.out+t.out,a.work+t.work+2⟩

theorem addUp_spec {f : X → Meter Int} (cost : ∀ x ∈ xs, (f x).work ≤ b) :
    (addUp f xs).out = (xs.map fun x => (f x).out).sum ∧
    (addUp f xs).work ≤ 1+(b+2)*xs.length := by
  induction xs with
  | nil => simp [addUp]
  | cons a xs h =>
    obtain ⟨ans,w⟩ := h (fun x mx => cost x (List.mem_cons_of_mem _ mx))
    have := cost _ List.mem_cons_self
    simp only [addUp,List.map_cons,List.sum_cons,ans,List.length_cons,Nat.mul_succ,true_and]
    omega

theorem sameSum (p : xs.Perm ys) (f : X → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ l r => exact l.trans r

def atMost (xs : List Nat) (j i : Nat) : Meter Bool :=
  if h : i < xs.length then ⟨decide (xs[i] < j),2⟩ else ⟨false,1⟩

def rank (xs : List Nat) (j : Nat) := bisect (atMost xs j) 0 xs.length

def before (j : Nat) (f : Nat → Int) (i : Nat) := if i < j then f i else 0

theorem restrict (j : Nat) (lt : j ≤ n) (f : Nat → Int) :
    ((List.range n).map (before j f)).sum = ((List.range j).map f).sum := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [List.range_add,List.map_append,List.sum_append]
  have eq : (List.range j).map (before j f) = (List.range j).map f :=
    List.map_congr_left (fun i mi => ite_eq_left (List.mem_range.mp mi))
  rw [eq,List.map_map,show (before j f ∘ (fun x => j+x)) = fun _ => (0 : Int) by
    funext i;exact ite_eq_right (by omega : ¬j+i<j),List.map_const',List.sum_replicate_int]
  simp

def rankFee (n : Nat) := 1+(2+1)*depth n

theorem rank_spec (sorted : is.Pairwise (· ≤ ·)) (len : is.length ≤ n) (j : Nat)
    (f : Nat → Int) (v : Int) (const : ∀ i ∈ is, f i = v) :
    let z := rank is j
    z.out ≤ is.length ∧ (↑z.out : Int)*v = (is.map (before j f)).sum ∧
    z.work ≤ rankFee n := by
  have lt (i) (hi : i < is.length) :
      (atMost is j i).out = true ↔ is[i] < j := by simp [atMost,hi]
  obtain ⟨b,sep,w⟩ := locate (p:=atMost is j) (c:=2)
    (Nat.lt_of_le_of_lt len (depth_lt n))
    (fun i hi => by simp [atMost,hi]) (by
      intro i t l ht yes
      have hi := Nat.lt_trans l ht
      exact (lt i hi).mpr (Nat.lt_of_le_of_lt
        (List.pairwise_iff_getElem.mp sorted i t hi ht l) ((lt t ht).mp yes)))
  let r := (rank is j).out
  have bd : r ≤ is.length := b
  have pos (i) (h : i < is.length) : is[i] < j ↔ i < r := (lt i h).symm.trans (sep i h)
  have first : (is.take r).map (before j f) = List.replicate (is.take r).length v := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    rw [List.length_take] at hi
    rw [before,ite_eq_left ((pos i (by omega)).mpr (by omega)),const _ (List.getElem_mem _)]
  have last : (is.drop r).map (before j f) = List.replicate (is.drop r).length 0 := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    rw [List.length_drop] at hi
    exact ite_eq_right (mt (pos (r+i) (by omega)).mp (by omega))
  refine ⟨b,?_,w⟩
  have sum := congrArg (fun z => (z.map (before j f)).sum) (List.take_append_drop r is)
  simp only [List.map_append,List.sum_append,first,last,List.sum_replicate_int,
    List.length_take,Nat.min_eq_left bd,Int.mul_zero,Int.add_zero] at sum
  exact sum

end Diameter.Short
