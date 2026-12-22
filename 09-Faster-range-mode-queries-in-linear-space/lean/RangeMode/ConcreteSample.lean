module

public import RangeMode.ConcreteImage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem sorted {A : List Nat} {x j : Nat}
    (hl : Positions.base A x ≤ j) (hr : j < Positions.base A x + A.count x) :
    orderedKey A j = x := by
  have h := Positions.fits A x
  have hj : j < A.length := by omega
  have hp : (A.take 0).count x < j-Positions.base A x+1 := by simp
  have hq : j-Positions.base A x+1 ≤ (A.take A.length).count x := by
    rw [List.take_length]; omega
  obtain ⟨i,_,hi,hx,hk,_⟩ := crossing (Nat.le_refl _) (Nat.zero_le _) hp hq
  have he : Positions.cell A i = j := by
    rw [Positions.cell,Positions.ord,hx]
    omega
  have ht := (Positions.scatter hi).2
  rw [he] at ht
  rw [orderedKey,ite_eq_left hj,ht,Nat.add_sub_cancel,hx]

theorem covered {A : List Nat} {g b L} (h : Linear.Scale A.length g b L) :
    Covers A (sample A (2^g)) g b := by
  intro x hx
  let a := Positions.base A x
  let i := a/2^g+1
  have hp : 0 < 2^g := Nat.pow_pos (by decide)
  have he := Nat.mod_add_div a (2^g)
  rw [Nat.mul_comm] at he
  have hb := Nat.mod_lt a hp
  have hxi : a ≤ i*2^g ∧ i*2^g < a+A.count x := by
    dsimp [i]; rw [Nat.succ_mul]; omega
  have hb' : i*2^g < 2^b*2^g := by
    rw [h.product]
    have ht : a+A.count x ≤ A.length := Positions.fits A x
    have hu := h.low
    omega
  exact ⟨i,Nat.lt_of_mul_lt_mul_right hb',sorted hxi.1 hxi.2⟩

theorem pair_lt {i j B s : Nat} (hi : i < B) (hj : j < s) : i*s+j < B*s := by
  have ht := Nat.mul_le_mul_right s (show i+1 ≤ B from hi)
  rw [Nat.succ_mul] at ht
  omega

theorem index_stays {A : List Nat} {g b L m} (h : Linear.Scale A.length g b L)
    (hm : Index A g b L m) {u : Tape} (hk : Keep (32*A.length) m u) :
    Index A g b L u := by
  have hn := h.hn
  have hs := h.small
  have hB : 2^b * 2^g ≤ 2*A.length := by rw [h.product]; exact h.high
  have hD := stride_fit h
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro i hi
      exact (hk i (by omega)).trans (hm.pos.item i hi)
    · intro i hi
      exact (hk _ (show A.length+i < _ by omega)).trans (hm.pos.start i hi)
    · intro i hi
      have ht := Positions.fits A (Positions.key A i)
      have hh : m (A.length+i) = Positions.base A (Positions.key A i) := hm.pos.start i hi
      have he : m (2*A.length+m (A.length+i)) = _ := hm.pos.size i hi
      dsimp only [occ]
      rw [hk (A.length+i) (by omega),hk (2*A.length+m (A.length+i)) (by omega),he]
    · intro i hi
      exact (hk _ (show 3*A.length+i < _ by omega)).trans (hm.pos.idx i hi)
    · intro x k hq
      have ht := Positions.fits A x
      exact (hk (4*A.length+(Positions.base A x+k)) (by omega)).trans (hm.pos.atEnd x k hq)
  · constructor
    · intro i hi
      rw [hk _ (by omega),hm.heavy.key i hi]
    · intro i j hi hj
      have ht := pair_lt hi hj
      rw [hk _ (by omega),hm.heavy.count i j hi hj]
  · constructor
    · intro i d hi hd
      have ht := pair_lt hi hd
      rw [hk _ (by omega),hm.rows.rank i d hi hd]
    · intro i d hi hd
      have ht := pair_lt hi hd
      rw [hk _ (by omega),hm.rows.data i d hi hd]

end RangeMode.Concrete
