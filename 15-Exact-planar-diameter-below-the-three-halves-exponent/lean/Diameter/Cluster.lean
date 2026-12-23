module

public import Diameter.TreeSignal
public import Diameter.Trie

@[expose] public section

/-!
# Locating a hidden inner face by contracting fixed clusters

A face query supplies signed residuals on darts. Every cluster
avoids the exterior, so the sum over its boundary is nonzero exactly
when it contains the unique nonzero inner face.
-/

namespace Diameter.Cluster

open Planar.QCircuit

inductive Plan (D F : Type) where
  | leaf (f : F)
  | branch (boundary : List D) (left right : Plan D F)

structure Row (D F : Type) where
  rim : List D
  plan : Plan D F

variable {D F : Type}

def budget : Plan D F → Nat
  | .leaf _ => 0
  | .branch ds x y => ds.length + 1 + max (budget x) (budget y)

def evaluate (w : D → Meter Int) : List D → Meter Int
  | [] => ⟨0,1⟩
  | d::ds =>
    let x := w d
    let y := evaluate w ds
    ⟨x.out+y.out,x.work+y.work+1⟩

def trace (w : D → Meter Int) : Plan D F → Meter F
  | .leaf f => ⟨f,1⟩
  | .branch ds l r =>
    let x := evaluate w ds
    (if x.out = 0 then trace w r else trace w l).add (x.work+1)

def search (w : D → Meter Int) (fallback : F) : List (Row D F) → Meter F
  | [] => ⟨fallback,1⟩
  | t::ts =>
    let x := evaluate w t.rim
    (if x.out = 0 then search w fallback ts else trace w t.plan).add (x.work+1)

def reads (w : D → Meter Int) (v : D → Int) (fee : Nat) :=
  ∀ d, (w d).out = v d ∧ (w d).work ≤ fee

def score (v : D → Int) (x : Row D F) := add x.rim v

def mass (v : D → Int) (xs : List (Row D F)) : Nat :=
  (xs.map (fun x => if score v x = 0 then 0 else 1)).sum

def Hits (w : D → Meter Int) (v : D → Int) (target : F) (xs : List (Row D F)) :=
  mass v xs = 1 ∧ ∀ x ∈ xs, score v x ≠ 0 → (trace w x.plan).out = target

def Short (h : Nat) (xs : List (Row D F)) := ∀ x ∈ xs, budget x.plan ≤ h

def Bounded (xs : List (Row D F)) := ∀ x ∈ xs, x.rim.length ≤ 3

def darts (xs : List (Row D F)) := xs.flatMap Row.rim

variable {w : D → Meter Int} {v : D → Int} {h fee : Nat} {target : F}
  {x y z : Row D F} {xs ys zs : List (Row D F)}

theorem evaluate_spec (ok : reads w v fee) (ds : List D) :
    (evaluate w ds).out = add ds v ∧ (evaluate w ds).work ≤ 1+ds.length*(fee+1) := by
  induction ds with
  | nil => exact ⟨rfl,by simp [evaluate]⟩
  | cons d ds ih =>
    obtain ⟨eq,bound⟩ := ok d
    rw [evaluate,cons,List.length_cons,Nat.succ_mul ds.length]
    exact ⟨by simp only [eq,ih.1],by simp only; omega⟩

theorem trace_cost (ok : reads w v fee) (t : Plan D F) :
    (trace w t).work ≤ 1+budget t*(fee+2) := by
  induction t with
  | leaf => simp [trace,budget]
  | branch ds x y ih jh =>
    have := (evaluate_spec ok ds).2
    have a := Nat.mul_le_mul_right (fee+2) (Nat.le_max_left (budget x) (budget y))
    have b := Nat.mul_le_mul_right (fee+2) (Nat.le_max_right (budget x) (budget y))
    have c := Nat.mul_le_mul_left ds.length (show fee+1 ≤ fee+2 by omega)
    have e : ds.length*(fee+1)+2 ≤ (ds.length+1)*(fee+2) := by
      rw [Nat.succ_mul]; omega
    simp only [trace,budget,Meter.add_work,Nat.add_mul]
    split <;> omega

theorem mass_cons (v : D → Int) (x : Row D F) (xs : List (Row D F)) :
    mass v (x::xs) = (if score v x = 0 then 0 else 1) + mass v xs := by
  simp [mass]

theorem mass_append (v : D → Int) (xs ys : List (Row D F)) :
    mass v (xs++ys) = mass v xs + mass v ys := by simp [mass]

theorem mass_perm (h : xs.Perm ys) (v : D → Int) : mass v xs = mass v ys :=
  (h.map (fun x => if score v x = 0 then 0 else 1)).sum_nat

theorem mass_zero (h : mass v xs = 0) (m : x ∈ xs) : score v x = 0 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [mass_cons] at h
    rcases List.mem_cons.mp m with rfl|m
    · split at h <;> first | assumption | omega
    exact ih (by omega) m

theorem search_spec (ok : reads w v fee) (hit : Hits w v target xs)
    (short : Short h xs) (size : Bounded xs) (fallback : F) :
    (search w fallback xs).out = target ∧
    (search w fallback xs).work ≤ 1+(h+4*xs.length)*(fee+2) := by
  induction xs with
  | nil => have bad : 0 = 1 := hit.1; contradiction
  | cons x xs ih =>
    obtain ⟨one,found⟩ := hit
    rw [mass_cons] at one
    have := size x (.head _)
    obtain ⟨eq,time⟩ := evaluate_spec ok x.rim
    have a := Nat.mul_le_mul_right (fee+1) this
    have c : h+4*(xs.length+1) = (h+4*xs.length)+4 := by omega
    rw [search,List.length_cons,c,Nat.add_mul (h+4*xs.length)]
    simp only [Meter.add_out,Meter.add_work,eq]
    split
    next empty =>
      have z : score v x = 0 := empty
      rw [ite_eq_left z] at one
      obtain ⟨yes,bound⟩ := ih ⟨by omega,fun y m => found y (.tail _ m)⟩
        (fun y m => short y (.tail _ m)) (fun y m => size y (.tail _ m))
      exact ⟨yes,by omega⟩
    next success =>
      have := trace_cost ok x.plan
      have b := Nat.mul_le_mul_right (fee+2)
        (show budget x.plan ≤ h+4*xs.length from Nat.le_trans (short _ (.head _)) (by omega))
      exact ⟨found _ (.head _) success,by omega⟩

end Diameter.Cluster
