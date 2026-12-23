module

public import Diameter.Endpoint
public import Diameter.FilterBill

@[expose] public section

/-!
# From the contraction table to intervals of chosen original parents
-/

namespace Diameter.Multiple

open Planar.QCircuit Climb Meter TimeLine

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k : Nat} {L : A.Listing face m} {K : V → Nat}
  {T : Table V D} {xs : List V} {x : V} {d : D}

abbrev Rows (V D : Type) := List (V × D)
abbrev Events (V D : Type) := List (Span (V × D))

def done (K : V → Nat) (T : Table V D) (x : V) : Meter (Option (V × D)) :=
  let s := see K T x
  ⟨match s.out with
    | some p => if p.stem.isSome then some (x,p.left) else none
    | none => none,s.work+3⟩

def frozen (K : V → Nat) (T : Table V D) (xs : List V) := gather (done K T) xs

theorem frozen_cost (key : Keys K k) (T : Table V D) (xs : List V) :
    (frozen K T xs).work ≤ 1+xs.length*(k+6) := by
  apply gather_cost (k:=k+4)
  intro x _
  exact Nat.add_le_add_right (T.key_cost (key.size x)) 3

theorem partition (ok : Recorded P L l r K T xs) :
    (((frozen K T xs).out.map Prod.fst) ++ (gather (still K T) xs).out).Perm xs := by
  suffices h : ∀ ys : List V, ys ⊆ xs →
      (((frozen K T ys).out.map Prod.fst) ++ (gather (still K T) ys).out).Perm ys from
    h xs (fun _ b => b)
  intro ys sub
  induction ys with
  | nil => exact .refl _
  | cons x ys ih =>
    obtain ⟨p,hit,_⟩ := ok.stored _ (sub (.head _))
    have u := ih (fun _ m => sub (.tail _ m))
    simp only [frozen,gather,done,still,hit]
    cases eq : p.stem
    · simpa only [frozen,eq,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using
        (List.perm_middle.trans (.cons x u))
    · exact .cons x u

theorem frozen_mem (m : (x,d) ∈ (frozen K T xs).out) :
    ∃ p, (see K T x).out = some p ∧ p.stem.isSome ∧ d = p.left := by
  obtain ⟨y,_,e⟩ := gather_mem.mp m
  simp only [done] at e
  split at e
  next p h =>
    split at e
    next b =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨p,h,b,rfl⟩
    contradiction
  contradiction

def RowsMatch (P : Paths A w order) (s : V) (I : Instance V D) (xs : Rows V D) :=
  (xs.map Prod.fst).Perm I.nodes ∧ ∀ x d, (x,d) ∈ xs → d = (P.tree s).pick x

theorem RowsMatch.extend [DecidableEq D] {ys : Rows V D} (q : Slice P I L l r)
    (S : A.Sphere face n h f) (ok : Recorded P L l r K T I.nodes)
    (lo : l ≤ i) (hi : i ≤ r)
    (child : RowsMatch P (L.point i) (reduce K ord I T).out ys) :
    RowsMatch P (L.point i) I ((frozen K T I.nodes).out ++ ys) := by
  constructor
  · rw [List.map_append]
    exact (child.1.append_left _).trans (partition ok)
  intro x d u
  rcases List.mem_append.mp u with a|a
  · obtain ⟨p,h,e,rfl⟩ := frozen_mem a
    exact Correct.frozen q S (ok.mem h) (ok.get h).1 e lo hi
  exact child.2 _ _ a

def singleRows (a : Parents V D) (xs : List V) :=
  visit (fun x => ((a x).next (fun e => Meter.unit (x,e.last)))) xs

theorem singleRows_spec {s : V} {a : Parents V D} (ok : Matches P I k s a) :
    RowsMatch P s I (singleRows a I.nodes).out ∧
    (singleRows a I.nodes).work ≤ 1+I.nodes.length*(k+7) := by
  constructor
  · rw [singleRows,visit_out]
    refine ⟨by simp [Function.comp_def,Meter.unit],?_⟩
    intro x d u
    obtain ⟨y,m,h⟩ := List.mem_map.mp u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (ok.chosen _ m).final
  apply visit_cost (k:=k+5)
  intro x m
  have := ok.cheap _ m
  simp only [Meter.next_work,Meter.unit]
  omega

def emit (l r : Nat) (xs : Rows V D) : Events V D :=
  xs.map (fun p => ⟨l,r+1,p⟩)

theorem emit_now (l r i : Nat) (xs : Rows V D) :
    now i (emit l r xs) = if l ≤ i ∧ i ≤ r then xs else [] := by
  induction xs with
  | nil => simp [emit,now]
  | cons p xs ih =>
    rw [show emit l r (p::xs) = ⟨l,r+1,p⟩::emit l r xs from rfl,now_cons,ih]
    simp only [Nat.lt_succ_iff]
    split <;> rfl

theorem now_append (a b : Events V D) (i : Nat) :
    now i (a++b) = now i a ++ now i b := by simp [now]

end Diameter.Multiple
