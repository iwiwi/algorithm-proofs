module

public import Diameter.Sort
public import Diameter.Tables

@[expose] public section

/-!
# A sparse table with a fallback

A key may occur several times. Repeated keys have the same value.
The size of a key plays no role in the number of comparisons.
-/

namespace Diameter.Labels

open Meter

abbrev Entry := Nat × Int
abbrev Table := Int × Array Entry

def earlier (x y : Entry) : Meter Bool := ⟨decide (x.1 ≤ y.1),2⟩

def build (fallback : Int) (xs : List Entry) : Meter Table :=
  let z := Sort.order earlier xs
  ⟨(fallback,z.out.toArray),z.work+xs.length+2⟩

def test (a : Array Entry) (c j : Nat) : Meter Bool :=
  ⟨decide ((read a j).out.1 < c),3⟩

def get (a : Table) (c : Nat) : Meter Int :=
  let q := bisect (test a.2 c) 0 a.2.size
  let e := (read a.2 q.out).out
  ⟨if q.out < a.2.size ∧ e.1 = c then e.2 else a.1,q.work+6⟩

def buildFee (z : Nat) := 2+(Sort.budget 2 (depth z)+2)*z+z+2
def fee (z : Nat) := 1+4*depth z+6

variable {xs : List Entry} {z : Nat}

theorem sorted (xs : List Entry) :
    let a := Sort.order earlier xs
    a.out.Perm xs ∧ a.out.Pairwise (fun x y => x.1 ≤ y.1) ∧
      a.work ≤ 2+(Sort.budget 2 (depth xs.length)+2)*xs.length :=
  Sort.order_spec ⟨fun _ _ _ _ => Nat.le_total ..,
    fun _ _ _ _ _ _ => Nat.le_trans,fun _ _ _ _ => ⟨decide_eq_true_iff,Nat.le_refl _⟩⟩

theorem charge (f : Int) (size : xs.length ≤ z) :
    (build f xs).work ≤ buildFee z := by
  have le := depth_mono size
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans (sorted xs).2.2 ?_) size) _
  unfold Sort.budget
  exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) size) _

theorem gap (ord : xs.Pairwise (fun x y => x.1 ≤ y.1)) (c : Nat) :
    ∃ i, i ≤ xs.length ∧ ∀ j (h : j < xs.length), xs[j].1 < c ↔ j < i := by
  let p := fun j => (test xs.toArray c j).out
  let i := lastPass p xs.length
  have e (j) (h : j < xs.length) : p j = true ↔ xs[j].1 < c := by
    simp [p,test,Meter.read,h]
  refine ⟨i,lastPass_le ..,fun j h => ⟨fun t => lastPass_greatest h ((e j h).mpr t),?_⟩⟩
  intro l
  have len : i ≤ xs.length := lastPass_le ..
  cases m : i with
  | zero => omega
  | succ k =>
    have b : k < xs.length := by omega
    have yes := (e k b).mp (lastPass_pass (p:=p) (k:=xs.length) m)
    rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|lt
    · exact yes
    exact Nat.lt_of_le_of_lt (List.pairwise_iff_getElem.mp ord j k h b lt) yes

theorem serves (f : Int) (F : Nat → Int) (size : xs.length ≤ z)
    (correct : ∀ x ∈ xs, x.2 = F x.1)
    (full : ∀ c, (∀ x ∈ xs, x.1 ≠ c) → F c = f) (c : Nat) :
    let a := get (build f xs).out c
    a.out = F c ∧ a.work ≤ fee z := by
  let ys := (Sort.order earlier xs).out
  have perm : ys.Perm xs := (sorted xs).1
  have ord : ys.Pairwise (fun x y => x.1 ≤ y.1) := (sorted xs).2.1
  obtain ⟨i,h,cut⟩ := gap ord c
  have small : ys.toArray.size < 2^depth z := by
    rw [List.size_toArray,perm.length_eq]
    exact Nat.lt_of_le_of_lt size (depth_lt z)
  obtain ⟨hit,cost⟩ := bisect_spec (p:=test ys.toArray c) (fee:=3) small
    (Nat.zero_le i) (by simpa using h) (by
      intro j _ l
      have m : j < ys.length := by simpa using l
      simpa [test,Meter.read,m] using cut j m)
  change (get (f,ys.toArray) c).out = _ ∧ _
  refine ⟨?_,Nat.add_le_add_right cost 6⟩
  have readAt (v : i < ys.length) : (read ys.toArray i).out = ys[i] := by simp [Meter.read,v]
  dsimp only [get]
  rw [hit,List.size_toArray]
  split
  next t =>
    have v := correct _ (perm.subset (List.getElem_mem t.1))
    rw [readAt t.1] at t ⊢
    exact v.trans (congrArg F t.2)
  next t =>
    symm
    apply full
    intro x m e
    obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp (perm.symm.subset m)
    have le : i ≤ j := Nat.le_of_not_gt (fun s => by have := (cut j l).mpr s; omega)
    have b := Nat.lt_of_le_of_lt le l
    have u : c ≤ ys[i].1 := Nat.le_of_not_gt (fun s => Nat.lt_irrefl i ((cut i b).mp s))
    apply t
    rw [readAt b]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact ⟨b,e⟩
    have w : ys[i].1 ≤ ys[j].1 := List.pairwise_iff_getElem.mp ord _ _ b l lt
    exact ⟨b,by omega⟩

end Diameter.Labels
