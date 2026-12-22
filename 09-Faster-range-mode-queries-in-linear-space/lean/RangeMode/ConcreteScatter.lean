module

public import RangeMode.ConcreteSlots

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def scatter (m : Tape) (n k i a : Nat) :=
  put (put (put (put m (n+i) a) (2*n+a) (k+1-a)) (3*n+i) (k-a)) (4*n+k) (i+1)

structure Stage (A xs : List Nat) (m : Tape) (k : Nat) : Prop extends Sorted A xs m where
  start : ∀ i, i < A.length → Positions.cell A i < k →
    m (A.length+i) = Positions.base A (Positions.key A i)
  ord : ∀ i, i < A.length → Positions.cell A i < k →
    m (3*A.length+i) = Positions.ord A i
  ends : ∀ j, j < k → m (4*A.length+j) = Positions.endAt A j
  size : ∀ x, 0 < A.count x → Positions.base A x + A.count x ≤ k →
    m (2*A.length+Positions.base A x) = A.count x

theorem stage_zero {A xs m} (s : Sorted A xs m) : Stage A xs m 0 :=
  ⟨s,fun _ _ h => by omega,fun _ _ h => by omega,fun _ h => by omega,
    fun _ _ _ => by omega⟩

theorem stage_done {A xs m} (s : Stage A xs m A.length) :
    Positions.Correct A (occ A.length m) := by
  refine ⟨s.raw,fun _ hi => s.start _ hi (Positions.scatter hi).1,?_,
    fun _ hi => s.ord _ hi (Positions.scatter hi).1,?_⟩
  · intro i hi
    have ht := Positions.ord_lt hi
    dsimp [occ]
    rw [s.start _ hi (Positions.scatter hi).1]
    exact s.size _ (by omega) (Positions.fits A _)
  · intro x k hk
    have ht := Positions.fits A x
    dsimp [occ]
    rw [s.ends _ (by omega),Positions.endAt_eq hk]

theorem disjoint_lists {A : List Nat} {x y} (h : x ≠ y) :
    Positions.base A x + A.count x ≤ Positions.base A y ∨
    Positions.base A y + A.count y ≤ Positions.base A x := by
  rcases Nat.lt_or_gt_of_ne h with hx | hx
  · exact Or.inl (Positions.ordered A hx)
  · exact Or.inr (Positions.ordered A hx)

theorem stage_size {A xs m k} (s : Stage A xs m k) (hk : k < xs.length)
    {x} (hx : 0 < A.count x) (h : Positions.base A x + A.count x ≤ k+1) :
    let a := Positions.base A (Positions.key A xs[k])
    (if Positions.base A x = a then k+1-a else m (2*A.length+Positions.base A x)) =
      A.count x := by
  obtain ⟨hl,hr⟩ := s.toSorted.key_range hk
  dsimp only
  by_cases he : x = Positions.key A xs[k]
  · subst x
    rw [ite_eq_left rfl]
    omega
  have ht := disjoint_lists (A := A) he
  rw [ite_eq_right (by omega)]
  exact s.size _ hx (by omega)

end RangeMode.Concrete
