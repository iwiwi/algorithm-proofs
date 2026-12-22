module

public import RangeMode.ConcreteOrder
public import RangeMode.MachineRepeat

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def Raw (A : List Nat) (m : Tape) :=
  ∀ i, i < A.length → m i = Positions.key A i

def Seg (b : Nat) (xs : List Nat) (m : Tape) := ∀ i (hi : i < xs.length), m (b+i) = xs[i]

theorem Seg.snoc {b xs m} (h : Seg b xs m) (x : Nat) :
    Seg b (xs++[x]) (put m (b+xs.length) x) := by
  intro i hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx,put,ite_eq_right (by omega),h i hx]
  · have he : i = xs.length := by simp at hi; omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp [put]

theorem Seg.nil (b : Nat) (m : Tape) : Seg b [] m := by
  intro i hi
  simp at hi

theorem Seg.keep {b xs m n v} (h : Seg b xs m) (hk : Keep n m v) (he : b+xs.length ≤ n) :
    Seg b xs v :=
  fun i hi => (hk (b+i) (by omega)).trans (h i hi)

theorem Raw.keep {A m n v} (h : Raw A m) (hk : Keep n m v) (he : A.length ≤ n) :
    Raw A v :=
  fun i hi => (hk i (by omega)).trans (h i hi)

theorem Seg.after {b xs m j x} (h : Seg b xs m) (hj : j < b) :
    Seg b xs (put m j x) := by
  intro i hi
  rw [put,ite_eq_right (by omega)]
  exact h i hi

/-- Source positions while sorting. -/
def baseIn (n : Nat) := 48*n
def baseOut (n : Nat) := 52*n

def idAt (i : Exp) := W (K 48 * R 0 + i)
def draft (i : Exp) := K 52 * R 0 + i

def emit :=
  write (draft (R 9)) (idAt (R 10)) ;;ₘ set 9 (R 9 + K 1)

def filterOne (lo : Bool) :=
  cond ((Exp.calc .shift (W (idAt (R 10))) (R 8)) % K 2) (K 0)
    (if lo then emit else skip) (if lo then skip else emit)

def pass (lo : Bool) :=
  set 10 (K 0) ;;ₘ loop (R 10) (R 0)
    (filterOne lo ;;ₘ set 10 (R 10 + K 1))

theorem emit_spec {r m : Tape} {n i x} (hn : r 0 = n) (hi : r 10 = i)
    (hx : m (baseIn n+i) = x) (hb : i < n) (hk : r 9 ≤ 2*n) :
    Exec (cap n) emit r m (put r 9 (r 9+1)) (put m (baseOut n+r 9) x) 2 := by
  unfold emit draft idAt
  refine Exec.seq (store ?_) (assign ?_)
  all_goals unfold cap baseOut; unfold baseIn at hx; msimp <;> omega

end RangeMode.Concrete
