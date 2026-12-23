module

public import Diameter.Cuts

@[expose] public section

namespace Diameter.Cuts

open Fan

variable {l b m : Nat} {c : Cuts b m} (a : Table c)
  {x y : Fin b} {i j : Fin m}

namespace Table

theorem owns : a.owner x = i ↔ c.Has x i :=
  ⟨fun h => h ▸ a.has x,c.single (a.has x)⟩

theorem first (i : Fin m) : a.owner (c.lo i) = i := a.owns.mpr (c.has_lo i)

theorem final (i : Fin m) : a.owner (c.hi i) = i := a.owns.mpr (c.has_hi i)

theorem ordered (lt : x.val ≤ y.val) : (a.owner x).val ≤ (a.owner y).val :=
  c.ordered (a.has x) (a.has y) lt

def turn (x : Fin b) := if x = c.hi (a.owner x) then some (a.owner x) else none

theorem same (x : Fin b) (h : a.turn x = none) : a.owner (step x) = a.owner x := by
  have lt : x.val < (c.hi (a.owner x)).val := by
    have ne : x ≠ c.hi (a.owner x) := by intro e; rw [turn,ite_eq_left e] at h;contradiction
    have := (a.has x).2
    have := c.last (a.owner x)
    omega
  have e : (step x).val = x.val+1 := ite_eq_left (by omega)
  have := (a.has x).1
  have := c.last (a.owner x)
  apply a.owns.mpr
  unfold Has
  omega

theorem boundary (x : Fin b) (i : Fin m) (e : a.turn x = some i) :
    c.hi i = x ∧ a.owner x = i ∧ a.owner (step x) = step i := by
  rw [turn] at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    refine ⟨h.symm,rfl,?_⟩
    exact (congrArg a.owner ((congrArg step h).trans (c.next _).symm)).trans (a.first _)
  contradiction

theorem endAt (i : Fin m) : a.turn (c.hi i) = some i := by
  simp [turn,a.final]

end Table

/-- Increasing positions of the marked occurrences in a longer list. -/
structure Placement (b l : Nat) where
  put : Fin b → Fin l
  inc : ∀ i j, i.val < j.val → (put i).val < (put j).val

namespace Placement

variable (s : Placement b l)

theorem mono (le : x.val ≤ y.val) : (s.put x).val ≤ (s.put y).val := by
  rcases Nat.eq_or_lt_of_le le with e|lt
  · rw [Fin.ext e];exact Nat.le_refl _
  exact Nat.le_of_lt (s.inc _ _ lt)

def start (c : Cuts b m) (i : Fin m) : Fin l :=
  if i.val = 0 then ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) (s.put (c.lo i)).isLt⟩
  else s.put (c.lo i)

def fill (c : Cuts b m) : Cuts l m where
  pos := c.pos
  lo := s.start c
  zero := by simp [start]
  inc i j lt := by
    have ne : j.val ≠ 0 := by omega
    have := s.inc _ _ (c.inc i j lt)
    rw [start,start,ite_eq_right ne]
    split <;> first | assumption | exact Nat.lt_of_le_of_lt (Nat.zero_le _) this

theorem fill_has (h : c.Has x i) : (s.fill c).Has (s.put x) i := by
  constructor
  · change (s.start c i).val ≤ _
    unfold start
    split
    · exact Nat.zero_le _
    exact s.mono h.1
  unfold stop
  split
  next hi =>
    have h' := h.2
    rw [stop,dite_eq_left hi] at h'
    change _ < (s.start c ⟨i.val+1,hi⟩).val
    rw [start,ite_eq_right (by dsimp;omega)]
    exact s.inc _ _ h'
  exact (s.put x).isLt

theorem owner (c : Cuts b m) (a : Table c) (d : Table (s.fill c)) (x : Fin b) :
    d.owner (s.put x) = a.owner x :=
  d.owns.mpr (s.fill_has (a.has x))

end Placement
end Diameter.Cuts
