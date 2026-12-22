module
public import Planar.QStage

@[expose] public section

/- Exact information needed at old endpoint samples. -/
namespace Planar.RPeak
open Planar.Reporting Planar.QCircuit Planar.QCircuit.Layout

variable {m g : Nat} {B : Blocks m g} {u : Fin g} {f : Nat → Int} {i j : Nat}

def edge (B : Blocks m g) (k : Nat) := ∃ u, B.lo u = k ∨ B.hi u = k

def high (B : Blocks m g) (f : Nat → Int) (u : Fin g) := max (f (B.lo u)) (f (B.hi u))

def fold (f : Nat → Int) (B : Blocks m g) : List (Fin g) → Int → Int
  | [],c => c
  | t::ts,c => fold f B ts (max c (high B f t))

def peak (B : Blocks m g) (f : Nat → Int) :=
  if h : 0 < g then fold f B (List.finRange g) (high B f ⟨0,h⟩) else 0

theorem folded (f : Nat → Int) (B : Blocks m g) (xs : List (Fin g)) (c : Int) :
    c ≤ fold f B xs c ∧ (∀ t ∈ xs, high B f t ≤ fold f B xs c) ∧
    (fold f B xs c = c ∨ ∃ t ∈ xs, fold f B xs c = high B f t) := by
  induction xs generalizing c with
  | nil => simp [fold]
  | cons t ts ih =>
    obtain ⟨ge,ls,h⟩ := ih (max c (high B f t))
    rw [fold]
    refine ⟨by omega,?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|q
      · omega
      · exact ls y q
    · rcases h with e|⟨s,h,e⟩
      · by_cases lt : c < high B f t
        · exact Or.inr ⟨t,List.mem_cons_self,by omega⟩
        · left; omega
      · exact Or.inr ⟨s,List.mem_cons_of_mem _ h,e⟩

theorem accurate (f : Nat → Int) (B : Blocks m g) (u : Fin g) :
    (∀ k, edge B k → f k ≤ peak B f) ∧ (∃ k, edge B k ∧ peak B f = f k) := by
  have pos : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  rw [peak,dite_eq_left pos]
  obtain ⟨_,all,whereAt⟩ := folded f B (List.finRange g) (high B f ⟨0,pos⟩)
  constructor
  · rintro _ ⟨v,rfl|rfl⟩ <;>
      have h := all v (by simp [List.finRange]) <;> unfold high at h ⊢ <;> omega
  · have hit : ∃ t, fold f B (List.finRange g) (high B f ⟨0,pos⟩) = high B f t := by
      rcases whereAt with eq|⟨v,_,e⟩
      · exact ⟨_,eq⟩
      · exact ⟨v,e⟩
    obtain ⟨t,ht⟩ := hit
    unfold high at ht ⊢
    by_cases a : f (B.hi t) ≤ f (B.lo t)
    · exact ⟨_,⟨t,Or.inl rfl⟩,by omega⟩
    · exact ⟨_,⟨t,Or.inr rfl⟩,by omega⟩

theorem apart (e : edge B j) (u : Fin g) : (j ≤ B.lo u ∨ B.hi u ≤ j) ∧ j < m := by
  obtain ⟨v,h⟩ := e
  have t := B.range v
  have q := B.bound v
  rcases Nat.lt_trichotomy u.val v.val with l|l|l
  · have := B.order _ _ l; omega
  · have : u = v := Fin.ext l
    subst u; omega
  · have := B.order _ _ l; omega

theorem inside (a : Circular f m) (t : B.has u i)
    (l : f (B.lo u) < f i) (r : f (B.hi u) < f i) : high B f u = peak B f := by
  obtain ⟨all,j,e,h⟩ := accurate f B u
  have p := all _ ⟨u,Or.inl rfl⟩
  have q := all _ ⟨u,Or.inr rfl⟩
  have s : B.lo u < i := Nat.lt_of_le_of_ne t.1 (by intro eq;rw [eq] at l;omega)
  have d : i < B.hi u := Nat.lt_of_le_of_ne t.2 (by intro eq;rw [eq] at r;omega)
  have b := B.bound u
  let z := high B f u
  have left : f (B.lo u) ≤ z := by unfold z high; omega
  have right : f (B.hi u) ≤ z := by unfold z high; omega
  have mid : ¬ f i ≤ z := by unfold z high; omega
  have le : z ≤ peak B f := by unfold z high;omega
  refine Int.le_antisymm le (Int.le_of_not_gt ?_)
  intro lt
  have outside : ¬ f j ≤ z := by omega
  obtain ⟨low|up,jm⟩ := apart e u
  · have strict : j < B.lo u := Nat.lt_of_le_of_ne low
      (by intro eq;rw [eq] at outside; contradiction)
    exact a z j _ _ _ strict s d b ⟨iff_of_false outside mid,iff_of_true left right,
      fun eq => outside (eq.mpr left)⟩
  · have strict : B.hi u < j := Nat.lt_of_le_of_ne up
      (by intro eq;rw [←eq] at outside; contradiction)
    exact a z _ _ _ _ s d strict jm ⟨iff_of_true left right,iff_of_false mid outside,
      fun eq => mid (eq.mp left)⟩

end Planar.RPeak
