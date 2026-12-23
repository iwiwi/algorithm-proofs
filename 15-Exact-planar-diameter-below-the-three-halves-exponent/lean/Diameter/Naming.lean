module

public import Diameter.Runs
public import Diameter.Profiles
public import Diameter.LexSearch
public import Diameter.Sort

@[expose] public section

/-!
# Profile dictionaries

Sort explicit integer lists and merge the equal runs.
The dictionary size uses the original planar distances.
-/

namespace Diameter

open Envelope

namespace Runs

variable {X : Type} {p : Sort.Compare X} {f : X → Nat → Int} {xs ys : List X}
  {bs : List (Group X)} {n d : Nat}

def Covers (f : X → Nat → Int) (n : Nat) (xs reps : List X) :=
  reps ⊆ xs ∧
  (∀ x ∈ xs, ∃ y ∈ reps, ∀ i, i < n → f x i = f y i) ∧
  reps.Pairwise (fun x y => ∃ j, j < n ∧ f x j ≠ f y j)

theorem Split.covers (s : Split (Lex f n 0) ys bs) (perm : ys.Perm xs) :
    Covers f n xs (bs.map Prod.fst) := by
  refine ⟨fun _ m => perm.subset (s.reps m),?_,s.distinct⟩
  intro x mx
  obtain ⟨z,m,l,r⟩ := s.cover (fun y _ => Lex.self _ _ _ y) (perm.symm.subset mx)
  exact ⟨z,m,fun _ h => l.eq r _ h⟩

theorem Covers.count {V D F : Type} {A : Planar.QCircuit.Layout V D} {face : D → F}
    {v h w R : Nat} {G : Graph V} {δ : V → V → Int}
    {center : X → V} {site : Nat → V} {reps : List X}
    (s : Covers f n xs reps) (sphere : A.Sphere face v h w) (dist : Realizes G δ)
    (draw : Drawn G A)
    (values : ∀ x ∈ xs, ∀ j, j < n → f x j = Profiles.relative δ center site x j)
    (bound : ∀ x ∈ xs, Profiles.Bounded f R n x) :
    reps.length ≤ (n*Profiles.length R+1)^3 := by
  apply Profiles.count sphere dist draw center site R n
  · intro x m j h
    rw [←values x (s.1 m) _ h]
    exact bound x (s.1 m) _ h
  · apply s.2.2.imp_of_mem
    intro x y mx my ne
    obtain ⟨j,jh,bad⟩ := ne
    refine ⟨j,jh,?_⟩
    rw [←values x (s.1 mx) _ jh,←values y (s.1 my) _ jh]
    exact bad

def bill (d n : Nat) := 4+(Sort.budget d (depth n)+d+4)*n

theorem named (ok : Sort.Ordered p (Lex f n 0) xs d) :
    let z := name p xs
    Covers f n xs (z.out.map Prod.fst) ∧ z.work ≤ bill d xs.length := by
  obtain ⟨ys,perm,s,w⟩ := name_spec ok
  exact ⟨s.covers perm,w⟩

end Runs

namespace Numeric

open Meter

structure Row where
  index : Nat
  values : Array Int
  deriving Inhabited

def data (x : Row) (i : Nat) := (read x.values i).out

def le (x y : Row) (i : Nat) : Nat → Meter Bool
  | 0 => ⟨true,1⟩
  | k+1 =>
    if data x i = data y i then (le x y (i+1) k).add 4
    else ⟨decide (data x i < data y i),4⟩

theorem le_spec (x y : Row) (i k : Nat) :
    ((le x y i k).out = true ↔ Lex data (i+k) i x y) ∧ (le x y i k).work ≤ 1+4*k := by
  induction k generalizing i with
  | zero =>
    simp only [le,Nat.add_zero]
    exact ⟨iff_of_true trivial (fun _ _ _ _ => by omega),by omega⟩
  | succ k ih =>
    obtain ⟨a,w⟩ := ih (i+1)
    rw [le]
    split
    next eq =>
      rw [add_out,a,add_work]
      refine ⟨?_,by omega⟩
      constructor
      · intro h j lo hi same
        by_cases e : i = j
        · subst j; omega
        exact h j (by omega) (by omega) (fun t u v => same _ (by omega) v)
      · intro h j lo hi same
        apply h j (by omega) (by omega)
        intro t u v
        by_cases e : i = t
        · exact e ▸ eq
        exact same _ (by omega) v
    next ne =>
      simp only [decide_eq_true_eq]
      refine ⟨?_,by omega⟩
      constructor
      · intro e j lo hi same
        by_cases h : i = j
        · subst j; omega
        exact (ne (same i (Nat.le_refl _) (by omega))).elim
      · intro h
        have := h.now (by omega)
        omega

theorem ordered (xs : List Row) (n : Nat) :
    Sort.Ordered (fun x y => le x y 0 n) (Lex data n 0) xs (1+4*n) where
  total x _ y _ := Lex.total _ _ _ x y
  trans _ _ _ _ _ _ := Lex.trans
  correct x _ y _ := by simpa using le_spec x y 0 n

def names (xs : List Row) (n : Nat) := Runs.name (fun x y => le x y 0 n) xs

theorem names_spec (xs : List Row) (n : Nat) :
    let z := names xs n
    Runs.Covers data n xs (z.out.map Prod.fst) ∧ z.work ≤ Runs.bill (1+4*n) xs.length :=
  Runs.named (ordered xs n)

end Numeric
end Diameter
