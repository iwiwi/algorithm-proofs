module

public import Diameter.Price.Decreases
public import Diameter.Scatter

@[expose] public section

/-!
# Sparse relaxation records and tables
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

abbrev Table := Trie Int
abbrev Offers (X : Type) := List (X × Int)
abbrev Action (X : Type) := Table → Meter (Offers X)

def atVertex (I : Index X n) (s : Trie α) [Inhabited α] (x : X) := s.key (I.key x).val

def price (I : Index X n) (s : Table) (x : X) := (atVertex I s x).out

def Found (xs : Offers X) (x : X) (z : Int) := ∃ a, (x,a) ∈ xs ∧ a ≤ z

def OffersFor (I : Index X n) (H : Graph X) (f : Action X) :=
  ∀ p x z, Found (f p).out x z ↔ ∃ y c, H x y c ∧ c + price I p y ≤ z

def keepMin (I : Index X n) : Offers X → Meter Table
  | [] => ⟨.empty,1⟩
  | (x,c)::xs =>
    let s := keepMin I xs
    let v := atVertex I s.out x
    (s.out.put (I.key x).val (min c v.out)).add (s.work+v.work+3)

def putAll {α : Type} [Inhabited α] (I : Index X n) : List (X × α) → Meter (Trie α)
  | [] => ⟨.empty,1⟩
  | (x,i)::xs =>
    let r := putAll I xs
    (r.out.put (I.key x).val i).add (r.work+3)

theorem read_fee {α : Type} [Inhabited α] (cap : n ≤ 2^k) (I : Index X n)
    (s : Trie α) (x : X) : (atVertex I s x).work ≤ k+1 :=
  s.key_cost (Nat.lt_of_lt_of_le (I.key x).isLt cap)

theorem read_after {α : Type} [Inhabited α] (I : Index X n) (s : Trie α) (i : α) (x : X) :
    (atVertex I (s.put (I.key x).val i).out x).out = i := by simp [atVertex]

theorem read_other {α : Type} [Inhabited α] (s : Trie α) (i : α) (e : x ≠ y) :
    (atVertex I (s.put (I.key y).val i).out x).out = (atVertex I s x).out :=
  s.other _ (fun p => e (I.inj (Fin.ext p)))

theorem min_spec (I : Index X n) (x : X) (z : Int) (xs : Offers X) :
    price I (keepMin I xs).out x ≤ z ↔ 0 ≤ z ∨ Found xs x z := by
  induction xs with
  | nil =>
    simp [keepMin,price,atVertex,Trie.key_empty,Found]
  | cons r xs ih =>
    obtain ⟨v,c⟩ := r
    have seen : Found ((v,c)::xs) x z ↔ x = v ∧ c ≤ z ∨ Found xs x z := by
      simp only [Found,List.mem_cons,Prod.mk.injEq]
      grind
    rw [keepMin,add_out,seen,price]
    by_cases p : x = v
    · subst v
      rw [read_after]
      unfold price at ih
      have m (a b : Int) : min a b ≤ z ↔ a ≤ z ∨ b ≤ z := by omega
      rw [m,ih]
      grind
    rw [read_other _ _ p]
    simpa [p,price] using ih

theorem put_spec {α : Type} [Inhabited α] (I : Index X n) {xs : List (X × α)}
    (hit : ∃ a, (x,a) ∈ xs) :
    (x,(atVertex I (putAll I xs).out x).out) ∈ xs := by
  induction xs with
  | nil => simp at hit
  | cons r xs ih =>
    obtain ⟨v,i⟩ := r
    rw [putAll,add_out]
    by_cases e : x = v
    · subst v
      rw [read_after]
      exact .head _
    rw [read_other _ _ e]
    apply List.mem_cons_of_mem
    obtain ⟨a,h⟩ := hit
    exact ih ⟨a,(List.mem_cons.mp h).resolve_left (fun u => e (Prod.mk.inj u).1)⟩

def minFee (k r : Nat) := 1+(2*k+5)*r
def putFee (k r : Nat) := 1+(k+4)*r

theorem min_work (cap : n ≤ 2^k) (I : Index X n) (xs : Offers X) :
    (keepMin I xs).work ≤ minFee k xs.length := by
  unfold minFee
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    obtain ⟨v,i⟩ := r
    have r := read_fee cap I (keepMin I xs).out v
    have w := (keepMin I xs).out.put_cost (min i (price I (keepMin I xs).out v))
      (Nat.lt_of_lt_of_le (I.key v).isLt cap)
    rw [keepMin,add_work,List.length_cons,Nat.mul_succ]
    unfold price at w;omega

theorem put_work {α : Type} [Inhabited α] (cap : n ≤ 2^k) (I : Index X n) (xs : List (X × α)) :
    (putAll I xs).work ≤ putFee k xs.length := by
  unfold putFee
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih =>
    obtain ⟨v,i⟩ := r
    have w := (putAll I xs).out.put_cost i (Nat.lt_of_lt_of_le (I.key v).isLt cap)
    rw [putAll,add_work,List.length_cons,Nat.mul_succ]
    omega

end Diameter.Price
