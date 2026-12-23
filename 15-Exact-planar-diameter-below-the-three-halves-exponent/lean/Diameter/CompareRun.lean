module

public import Diameter.CompareSignal

@[expose] public section

namespace Diameter.Probe

open Planar.QCircuit Multiple TimeLine

variable {V D F : Type} {A : Layout V D} {face : D → F} {P W n h f m k : Nat}
  {w : D → Int} {t : Int} {s : V} {q : Nat → V → Int} {L : A.Listing face m}

variable [DecidableEq D]

def howMany (xs : List D) (d : D) : Int :=
  (xs.map fun x => if x = d then (1 : Int) else 0).sum

theorem howMany_eq {xs : List D} (nd : xs.Nodup) (d : D) :
    howMany xs d = if d ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [howMany]
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [show howMany (x::xs) d = (if x = d then 1 else 0) + howMany xs d by simp [howMany],
      ih nd]
    by_cases e : x = d
    · subst x;simp [no]
    simp [e,Ne.symm e]

def value (xs : List (Span D)) (i : Nat) (d : D) := howMany (now i xs) d

theorem value_append (xs ys : List (Span D)) (i : Nat) (d : D) :
    value (xs++ys) i d = value xs i d + value ys i d := by simp [value,howMany,now]

def one (A : Layout V D) (I : Planar.QCircuit.Index V n) (J : Planar.QCircuit.Index D h)
    (w : D → Int) (L : A.Listing face m) (P W k : Nat) (t : Int) :
    Meter (List (Span D)) :=
  letI : Inhabited (Dart D) := ⟨.old L.first⟩
  letI : Inhabited (Node V D) := ⟨.inr L.first⟩
  let a := Cofacial.build (map A) (I.sum J) (index J) (price w P W t)
    (.fromX L.first) (fun i : Fin m => .fromX (L.atD i.val)) k
  ⟨signals a.out.changes,a.work+4*a.out.changes.length+5⟩

def limit (h m k : Nat) := Cofacial.limit (h+(h+h+(h+h))) m k

def fee (n h m k : Nat) := Cofacial.fee (n+h) (h+(h+h+(h+h))) m k+4*limit h m k+5

variable (S : A.Sphere face n h f) (lo : ∀ e, 0 ≤ w e) (hi : ∀ e, w e ≤ (P : Int))
  (δ : ∀ i, i < m → ∀ x, Shortest (network A w) (L.point i) x (q i x))
  (count : 0 < m) (cap : n+h+m ≤ 2^k) (room : h+(h+h+(h+h))+m*2 < 2^k)

include lo hi δ count cap room

theorem one_spec (u : -(W : Int) ≤ t) :
    let z := one A S.vertices S.darts w L P W k t
    z.work ≤ fee n h m k ∧ z.out.length ≤ limit h m k ∧
    ∀ i, i < m → ∀ d, value z.out i d =
      if t < q i (A.vertex d) - q i (A.End d) then 1 else 0 := by
  letI : Inhabited (Dart D) := ⟨.old L.first⟩
  letI : Inhabited (Node V D) := ⟨.inr L.first⟩
  have ok := Cofacial.build_spec (sphere S L.first) (listing S.toValid L)
    (nonneg (P:=P) lo u) count cap room
  obtain ⟨data,num,work⟩ := ok
  refine ⟨Nat.add_le_add_right (Nat.add_le_add work (Nat.mul_le_mul_left 4 num)) _,
    Nat.le_trans (List.length_filterMap_le _ _) num,?_⟩
  intro i z d
  obtain ⟨T,root,sch,r⟩ := data.trees i z
  have a := active S.toValid hi u (δ i z) root r sch (data.unique i z)
  exact (howMany_eq a.1 d).trans (by simp only [a.2 d])

def stack (A : Layout V D) (I : Planar.QCircuit.Index V n) (J : Planar.QCircuit.Index D h)
    (w : D → Int) (L : A.Listing face m) (P W k : Nat) : Nat → Meter (List (Span D))
  | 0 => ⟨[],1⟩
  | j+1 =>
    let a := one A I J w L P W k ((j : Int)-W)
    let z := stack A I J w L P W k j
    ⟨a.out++z.out,a.work+a.out.length+z.work+5⟩

theorem stack_spec (W j : Nat) :
    let z := stack A S.vertices S.darts w L P W k j
    z.work ≤ 1+(fee n h m k+limit h m k+5)*j ∧ z.out.length ≤ limit h m k*j ∧
    ∀ i, i < m → ∀ d, value z.out i d =
      min (j : Int) (max 0 (q i (A.vertex d) - q i (A.End d) + W)) := by
  induction j with
  | zero =>
    exact ⟨by simp [stack],by simp [stack],fun i _ d =>
      by simp [stack,value,howMany,now];omega⟩
  | succ j ih =>
    have t := one_spec S lo hi δ count cap room (W:=W) (t:=(j:Int)-W) (by omega)
    rw [stack,Nat.mul_succ,Nat.mul_succ]
    dsimp only at ih t ⊢
    rw [List.length_append]
    refine ⟨by omega,by omega,?_⟩
    intro i r d
    rw [value_append,t.2.2 _ r,ih.2.2 _ r]
    split <;> omega

end Diameter.Probe
