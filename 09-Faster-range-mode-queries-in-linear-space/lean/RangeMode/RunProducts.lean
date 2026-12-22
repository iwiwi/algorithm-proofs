module

public import RangeMode.RunTensor
public import RangeMode.RunCorrect

@[expose] public section

/-! Use ordinary products either in the query-pair orientation or
in the rotated orientation for computing all pivot votes at once. -/
namespace RangeMode.Run.Roots
open Euclid Probe

structure Triple where
  x : Nat → Nat → Nat
  y : Nat → Nat → Nat
  l : Matrix
  r : Matrix
  w : Nat → Nat → VectorI

namespace Triple

def target (u : Triple) (m i j k : Nat) :=
  u.l i k * u.r j k * u.w i j (u.x i k%m + u.y j k%m)

def left (u : Triple) (b d m t : Nat) : Matrix :=
  fun i k => u.l i k * evalAt b d t (u.x i k%m)

def right (u : Triple) (b d m t : Nat) : Matrix :=
  fun j k => u.r j k * evalAt b d t (u.y j k%m)

def weight (u : Triple) (b d t : Nat) : Matrix :=
  fun i j => output b d t (u.w i j)

theorem single (u : Triple) {b d m : Nat} (hb : 0 < b)
    (hm : 0 < m) (hs : m ≤ b^d) (i j k : Nat) :
    sumI (rank b d) (fun t =>
      u.left b d m t i k * u.right b d m t j k * u.weight b d t i j) =
    scale b d * u.target m i j k := by
  have hx := Nat.lt_of_lt_of_le (Nat.mod_lt (u.x i k) hm) hs
  have hy := Nat.lt_of_lt_of_le (Nat.mod_lt (u.y j k) hm) hs
  rw [target,Int.mul_left_comm,← tensor hb hx hy,← sum_scale]
  apply sumI_congr; intro t _
  unfold left right weight; ac_rfl

def pairProduct (u : Triple) (b d m n i j : Nat) :=
  sumI (rank b d) fun t =>
    entry n (u.left b d m t) (u.right b d m t) i j * u.weight b d t i j

theorem pairProduct_spec (u : Triple) {b d m : Nat} (hb : 0 < b)
    (hm : 0 < m) (hs : m ≤ b^d) (n i j : Nat) :
    u.pairProduct b d m n i j = scale b d * sumI n (u.target m i j) := by
  simp only [pairProduct,entry,dot,← sum_times]
  rw [sum_flip,← sum_scale]
  apply sumI_congr; intro k _
  exact u.single hb hm hs i j k

def trans (A : Matrix) : Matrix := fun j i => A i j

def rotated (u : Triple) (b d m n q k : Nat) :=
  sumI (rank b d) fun t => sumI q fun j =>
    entry n (trans (u.left b d m t)) (trans (u.weight b d t)) k j * u.right b d m t j k

theorem rotated_spec (u : Triple) {b d m : Nat} (hb : 0 < b)
    (hm : 0 < m) (hs : m ≤ b^d) (n q k : Nat) :
    u.rotated b d m n q k =
      scale b d * sumI n (fun i => sumI q (fun j => u.target m i j k)) := by
  simp only [rotated,entry,dot,trans,← sum_times]
  rw [sum_flip,sum_flip n q,← sum_scale]
  apply sumI_congr; intro j _
  rw [sum_flip,← sum_scale]
  apply sumI_congr; intro i _
  apply Eq.trans _ (u.single hb hm hs i j k)
  apply sumI_congr; intro t _
  exact Int.mul_right_comm _ _ _

end Triple

def modWeight (m c : Nat) (mask : Bool) : VectorI :=
  fun s => bit (mask && decide (s%m = c%m))

theorem masked (x y c m : Nat) (a b e : Bool) :
    (bit a : Int) * bit b * modWeight m c e (x%m+y%m) =
      (modEntry m x y c (a && b && e) : Int) := by
  cases a <;> cases b <;> cases e <;> simp [bit,modWeight,modEntry]

end RangeMode.Run.Roots
