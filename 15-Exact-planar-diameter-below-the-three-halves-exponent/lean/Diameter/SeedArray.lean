module

public import Diameter.Seeds
public import Diameter.IndexNetwork

@[expose] public section

/-!
# Initial labels from a short list

Only one tiny component contributes seeds, or there is a single zero
seed. The list holds the global terminal numbers and the local
distances before adding the extra unit. Sparse reduction by minimum
also works when several local ports have the same global number.
-/

namespace Diameter.Search.SeedArray

open Meter

abbrev Table := Trie (Option Int)

def ask (high : Int) (s : Table) (i : Nat) := ((s.key i).out).getD high

def insert (high : Int) (s : Table) (x : Bid) : Meter Table :=
  let v := s.key x.dst
  (s.put x.dst (some (min (x.cost+1) (v.out.getD high)))).add (v.work+2)

def reduce (high : Int) : List Bid → Meter Table
  | [] => ⟨.empty,1⟩
  | x::xs => (reduce high xs).next (fun s => insert high s x)

def value (high : Int) (xs : List Bid) := ask high (reduce high xs).out

variable {n h i : Nat} {high : Int} {xs : List Bid}

theorem singleton (high : Int) (x : Bid) (xs : List Bid) (i : Nat) :
    value high (x::xs) i =
      if i = x.dst then min (x.cost+1) (value high xs i) else value high xs i := by
  simp only [value,ask,reduce,next_out,insert,add_out,Trie.key_put]
  by_cases e : i = x.dst <;> simp [e]

theorem minimum (high : Int) (xs : List Bid) (i : Nat) (t : Int) :
    t ≤ value high xs i ↔ t ≤ high ∧ ∀ x ∈ xs, x.dst = i → t ≤ x.cost+1 := by
  induction xs with
  | nil =>
    rw [value,reduce,ask,Trie.key_empty]
    simp
    rfl
  | cons x xs ih =>
    rw [singleton]
    by_cases e : i = x.dst
    · rw [ite_eq_left e]
      have m : ∀ y z : Int, t ≤ min y z ↔ t ≤ y ∧ t ≤ z := fun y z => by omega
      rw [m,ih]
      simp [e]; grind
    rw [ite_eq_right e,ih]
    simp [Ne.symm e]

theorem reduce_work (h : Nat) (high : Int) (bound : ∀ x ∈ xs, x.dst < 2^h) :
    (reduce high xs).work ≤ 1+(2*h+5)*xs.length := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    have v := bound x (by simp)
    have c := ih (fun y m => bound y (List.mem_cons_of_mem _ m))
    let r := reduce high xs
    have a := r.out.key_cost v
    have b := r.out.put_cost (some (min (x.cost+1) (ask high r.out x.dst))) v
    dsimp only [r,ask] at a b
    simp only [reduce,next_work,insert,add_work,List.length_cons,Nat.mul_succ]
    omega

variable {V I : Type} {G : Graph V} {H : I → Graph V} {z : Division G H}
  {Q : Diameter.Quotient z n} {δ : V → V → Int} {s : V}

structure Lists (Q : Diameter.Quotient z n) (s : V) (xs : List Bid) : Prop where
  real : ∀ x ∈ xs, ∃ v, z.seed s v x.cost ∧ x.dst = Q.label v
  all : ∀ v t, z.seed s v t → Bid.mk t (Q.label v) ∈ xs

theorem Lists.valid (ls : Lists Q s xs) (dist : Realizes G δ)
    (pos : ∀ x y a, G x y a → 0 ≤ a) (bound : ∀ x y, δ x y < high) :
    Q.ValidSeed s (value high xs) δ where
  positive i _ := by
    have h := bound s s
    have t := (dist s s).1.nonnegative pos
    apply (minimum _ _ _ 1).mpr
    refine ⟨by omega,?_⟩
    intro x m _
    obtain ⟨v,e,_⟩ := ls.real _ m
    have := (z.seed_walk e).nonnegative pos
    omega
  high i hi := by
    apply (minimum ..).mpr
    refine ⟨?_,?_⟩
    · rw [Diameter.Quotient.price,ite_eq_right (Nat.ne_of_lt hi)]
      have := bound s (Q.rep i)
      omega
    intro x m e
    obtain ⟨v,p,r⟩ := ls.real _ m
    have := (dist s v).2 _ (z.seed_walk p)
    rw [←e,r,Q.priced s dist p.1]
    omega
  low v t p :=
    ((minimum high xs (Q.label v) _).mp (Int.le_refl _)).2 _ (ls.all v t p) rfl

theorem Lists.bound (ls : Lists Q s xs) (x : Bid) (m : x ∈ xs) : x.dst < n := by
  obtain ⟨v,p,e⟩ := ls.real x m
  rw [e]
  exact Q.range v p.1

end Diameter.Search.SeedArray
