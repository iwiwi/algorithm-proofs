module

public import RangeMode.ConcreteFilled
public import RangeMode.ConcreteSample

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem realEnd {A : List Nat} {m : Tape}
    (hp : Positions.Correct A (occ A.length m)) {M} (keys : ∀ x ∈ A, x < M)
    {j} (hj : j < A.length) :
    m (4*A.length+j) = Positions.endAt A j ∧
    0 < Positions.endAt A j ∧ Positions.endAt A j ≤ A.length := by
  obtain ⟨i,hi,he⟩ := Positions.scatter_full keys hj
  have h := (Positions.scatter hi).2
  have h' := hp.atEnd _ _ (Positions.ord_lt hi)
  rw [← Positions.endAt_eq (Positions.ord_lt hi)] at h'
  rw [← he]
  exact ⟨h',by omega,by omega⟩

def readSample :=
  cond (R 0) (R 8 * R 5) (set 16 (K 0))
    (set 16 (W (address 4 (R 8 * R 5) - K 1)))

theorem readSample_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (hm : Positions.Correct A (occ A.length m))
    (keys : ∀ x ∈ A, x < 2^(20*L)) {r : Tape} (hr : Params A.length g b L r)
    {k} (hk : k < 2^b) (h8 : r 8 = k) :
    Exec (cap A.length) readSample r m (put r 16 (sample A (2^g) k)) m 2 := by
  have h0 := hr.1
  have h5 := hr.2.2.1
  have hn := h.hn
  have hs : k * 2^g ≤ 2*A.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)) (by rw [h.product]; exact h.high)
  unfold readSample address sample orderedKey
  split
  · rename_i hj
    obtain ⟨he,hp,hb⟩ := realEnd hm keys hj
    have hv : m (Positions.endAt A (k*2^g)-1) = _ := hm.item _ (by omega)
    refine takeNo (t := 1) ?_ (assign ?_)
    all_goals unfold cap; msimp <;> omega
  · refine takeYes (t := 1) ?_ (assign ?_)
    all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
