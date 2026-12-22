module

public import RangeMode.PackedQuery
public import RangeMode.Asymptotic

@[expose] public section

/-! Power-of-two scheduling with integral bounds. The construction
requires only a fixed lower cutoff on the input bit length. -/
namespace RangeMode.Packed

structure Scale (n : Nat) (z : Plan) : Prop where
  hn : 0 < n
  low : n < z.Q*z.B
  flat : z.F = z.D
  high : z.N ≤ 4*n
  upper : z.a ≤ n.log2+1
  lower : n.log2+1 ≤ 2*z.a
  wide : z.a ≤ 2048*z.W
  thin : z.H ≤ 2*((n.log2+1).log2+1)

theorem make_room {a w h : Nat} (hs : 1024*2^w ≤ a) (hw : h+2 ≤ w) :
    2*a+1 ≤ 2^(a-(w-h)) := by
  have ht : 2^(w-h) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : w < 2^w := Nat.lt_two_pow_self
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) (n := w-h) : 0 < 2^(w-h))
  rw [← Nat.pow_add,show a-(w-h)+(w-h) = a by omega]
  apply Nat.le_trans _ (square_exponential a (by omega))
  calc
    _ ≤ 3*a*2^(w-h) := Nat.mul_le_mul_right _ (by omega)
    _ = a*(3*2^(w-h)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def powers (a w h : Nat) (hs : 1024*2^w ≤ a) (hw : h+2 ≤ w) (hh : w < 2^h) : Plan where
  D := 2^a
  F := 2^a
  C := 2^(a-(w-h))
  B := 2^(a-(w-h))
  Q := 2^(a+(w-h))
  G := 2^(a-h)
  W := 2^w
  H := 2^h
  t := 2^(w-h)
  e := 2^(a-h-6*w)
  a := a
  b := a-(w-h)
  f_pow := rfl
  f_eq := by rw [← Nat.pow_add]; congr 1; have : w < 2^w := Nat.lt_two_pow_self; omega
  bc := Nat.le_refl _
  b_pow := rfl
  d_eq := by rw [← Nat.pow_add]; congr 1; have : w < 2^w := Nat.lt_two_pow_self; omega
  q_eq := Nat.pow_add _ _ _
  grid := by rw [← Nat.pow_add]; congr 1; have : w < 2^w := Nat.lt_two_pow_self; omega
  buckets := by
    rw [← Nat.pow_mul,← Nat.pow_add]
    congr 1; have : w < 2^w := Nat.lt_two_pow_self; omega
  lanes := by rw [← Nat.pow_add]; congr 1; omega
  small := Nat.pow_lt_pow_right (by decide) hh
  hp := Nat.pow_pos (by decide)
  tp := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ w-h by omega)
  ep := Nat.pow_pos (by decide)
  head := hs
  room := make_room hs hw

def Large (n : Nat) := 2^20 ≤ n.log2+1

theorem constants {n : Nat} (hn : Large n) :
    let a := n.log2/2+1
    let w := a.log2-10
    let h := w.log2+1
    1024*2^w ≤ a ∧ h+2 ≤ w ∧ w < 2^h ∧ a ≤ 2048*2^w ∧
      2^h ≤ 2*((n.log2+1).log2+1) := by
  let a := n.log2/2+1
  let w := a.log2-10
  have ha : 2^19 ≤ a := by unfold Large at hn; dsimp [a]; omega
  have ha' : a ≠ 0 := by omega
  have hw : 19 ≤ a.log2 := (Nat.le_log2 ha').mpr ha
  have hw' : 9 ≤ w := by unfold w; omega
  have hl : w+10 = a.log2 := by unfold w; omega
  refine ⟨?_,?_,Nat.lt_log2_self,?_,?_⟩
  · change 2^10*2^w ≤ a
    rw [← Nat.pow_add,Nat.add_comm,hl]
    exact Nat.log2_self_le ha'
  · have hy : w < 2^(w-2) := by
      have hx := Nat.mul_le_mul_right (w-2) (show 3 ≤ w-2 by omega)
      exact Nat.lt_of_lt_of_le (by omega) (square_exponential (w-2) (by omega))
    have h' := (Nat.log2_lt (by omega : w ≠ 0)).mpr hy
    change w.log2+1+2 ≤ w
    omega
  · change a ≤ 2^11*2^w
    rw [← Nat.pow_add,show 11+w = a.log2+1 by omega]
    exact Nat.le_of_lt Nat.lt_log2_self
  · have hh : a.log2 ≤ (n.log2+1).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha') (by unfold a; omega))
    change 2^(w.log2+1) ≤ _
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega : w ≠ 0)) (by omega))

def schedule (n : Nat) (hn : Large n) :=
  let a := n.log2/2+1
  let w := a.log2-10
  powers a w (w.log2+1) (constants hn).1 (constants hn).2.1 (constants hn).2.2.1

theorem scale {n : Nat} (hn : Large n) : Scale n (schedule n hn) := by
  have hp : 0 < n := by
    cases n with
    | zero => contradiction
    | succ => omega
  let z := schedule n hn
  have hd : z.a = n.log2/2+1 := rfl
  have hr : n.log2+1 ≤ 2*z.a := by omega
  change Scale n z
  refine ⟨hp,?_,rfl,?_,by omega,hr,(constants hn).2.2.2.1,(constants hn).2.2.2.2⟩
  · rw [z.cover,← show z.F = z.D from rfl,← Plan.N,z.nb]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hr)
  · rw [z.nb,show 4 = 2^2 by decide]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hp)))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end RangeMode.Packed
