module

public import RangeMode.ConcreteRead

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def keyArea (n k : Nat) := 5*n+k
def countArea (n s k : Nat) := 7*n+k*s

structure Tables (A : List Nat) (s B k : Nat) (m : Tape) : Prop where
  pos : Positions.Correct A (occ A.length m)
  keys : RowPart m (5*A.length) k (sample A s)
  tab : ∀ t, t < k → RowPart m (countArea A.length s t) s (pre A s B t)

theorem Tables.next {A : List Nat} {s B k m v} (h : Tables A s B k m)
    (hb : k < 2*A.length)
    (hv : Keep (countArea A.length s k) (put m (keyArea A.length k) (sample A s k)) v)
    (hr : RowPart v (countArea A.length s k) s (pre A s B k)) :
    Tables A s B (k+1) v := by
  have hp := (Keep.self m (5*A.length)).edit (keyArea A.length k) (sample A s k)
    (Nat.le_add_right _ _)
  refine ⟨pos_keep h.pos (hp.chain hv (by unfold countArea; omega)) (Nat.le_refl _),
    h.keys.next.keep hv (by unfold countArea; omega),?_⟩
  intro t ht
  by_cases he : t = k
  · rwa [he]
  intro j hj
  have ht' : t < k := by omega
  have hi := pair_lt ht' hj
  rw [hv _ (by unfold countArea; omega),put,ite_eq_right (by unfold countArea keyArea; omega)]
  exact h.tab t ht' j hj

theorem Tables.done {A : List Nat} {s B m} (h : Tables A s B B m) :
    Prefix A s B m :=
  ⟨h.keys,fun i j hi hj => h.tab i hi j hj⟩

theorem prefix_keep {A : List Nat} {s B m v} (h : Prefix A s B m)
    (hb : B ≤ 2*A.length) (hp : B*s ≤ 2*A.length)
    (hk : Keep (9*A.length) m v) : Prefix A s B v := by
  constructor
  · intro i hi
    rw [hk _ (by omega),h.key i hi]
  · intro i j hi hj
    have ht := pair_lt hi hj
    rw [hk _ (by omega),h.count i j hi hj]

end RangeMode.Concrete
