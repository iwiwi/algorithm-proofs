module

public import RangeMode.ConcreteGrow

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem pos_keep {A : List Nat} {m v : Tape} {s}
    (h : Positions.Correct A (occ A.length m)) (hk : Keep s m v) (hs : 5*A.length ≤ s) :
    Positions.Correct A (occ A.length v) := by
  constructor
  · intro i hi; exact (hk i (by omega)).trans (h.item i hi)
  · intro i hi; exact (hk (A.length+i) (by omega)).trans (h.start i hi)
  · intro i hi
    have ht := Positions.fits A (Positions.key A i)
    have hh : m (A.length+i) = Positions.base A (Positions.key A i) := h.start i hi
    dsimp only [occ]
    rw [hk (A.length+i) (by omega),hk (2*A.length+m (A.length+i)) (by omega)]
    exact h.size i hi
  · intro i hi; exact (hk (3*A.length+i) (by omega)).trans (h.idx i hi)
  · intro x k hx
    have ht := Positions.fits A x
    exact (hk (4*A.length+(Positions.base A x+k)) (by omega)).trans (h.atEnd x k hx)

def atGrid (A : List Nat) (row : Bool) (s B q j : Nat) :=
  let v := quantity A row q (j*B)
  if row then min s v else v

def emitValue (row : Bool) :=
  let c := write (R 10 + R 9) (R 13)
  if row then cond (R 13) (R 5) c (write (R 10 + R 9) (R 5)) else c

theorem emitValue_spec {n s p j q} {r m : Tape} (h : p+j < cap n)
    (h5 : r 5 = s) (h9 : r 9 = j) (h10 : r 10 = p) (h13 : r 13 = q) (row : Bool) :
    Exec (cap n) (emitValue row) r m r (put m (p+j) (if row then min s q else q)) 2 := by
  have ev : Exec (cap n) (write (R 10 + R 9) (R 13)) r m r (put m (p+j) q) 1 :=
    store (by msimp)
  cases row
  · exact ev.le (by decide)
  · simp only [emitValue,ite_true]
    by_cases hs : q ≤ s
    · rw [Nat.min_eq_right hs]
      exact takeYes (by msimp) ev
    · rw [Nat.min_eq_left (by omega)]
      exact takeNo (by msimp <;> omega) (store (by msimp))

def RowPart (m : Tape) (p j : Nat) (f : Nat → Nat) := ∀ i, i < j → m (p+i) = f i

theorem RowPart.next {m p j f} (h : RowPart m p j f) :
    RowPart (put m (p+j) (f j)) p (j+1) f := by
  intro i hi
  by_cases he : i = j
  · subst i; simp [put]
  · rw [put,ite_eq_right (by omega),h _ (by omega)]

theorem RowPart.keep {m p j f s v} (h : RowPart m p j f) (hk : Keep s m v)
    (hs : p+j ≤ s) : RowPart v p j f :=
  fun i hi => (hk (p+i) (by omega)).trans (h i hi)

end RangeMode.Concrete
