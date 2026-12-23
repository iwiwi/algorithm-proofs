module

public import Convolution.Transform.Translate

@[expose] public section
set_option autoImplicit false

/-! Transform each operand, multiply corresponding rows, and transform
the result. Opposite slots isolate the desired high index. -/

namespace MSSC.Shifts

def rowsProduct (h m s : Nat) (f g : Nat → Nat → Int) (x : Nat) :=
  cyclic m (transform h m s f x) (transform h m s g x)

theorem expand {m : Nat} (hm : 0 < m) (h s : Nat) (f g : Nat → Nat → Int) (k z : Nat) :
    transform h m s (rowsProduct h m s f g) k z =
      total (List.range h) fun i => total (List.range h) fun j =>
        total (List.range h) fun x => cyclic m (f i) (g j) ((z+x*(i+j+k)*s)%m) := by
  unfold transform rowsProduct
  simp only [transformed_product hm]
  rw [total_rectangle]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  apply total_congr
  intro x _
  simp only [Nat.mul_add, Nat.add_mul]
  congr 2
  ac_rfl

theorem inversion (d s u : Nat) (hu : 2^d*s = 2*u) (hu' : 0 < u)
    (f g : Nat → Nat → Int) (k z : Nat) :
    let h := 2^d
    let m := 2*u
    let v := transform h m s (rowsProduct h m s f g)
    v k z - v k (z+u) = (h:Int) * total (List.range h) (fun i =>
      total (List.range h) fun j =>
        if (i+j+k)%h=0 then opposite u (cyclic m (f i) (g j)) z else 0) := by
  dsimp only
  rw [expand (by omega),expand (by omega)]
  simp only [← total_sub, ← total_mul_left]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  have a := orthogonal d s u hu (cyclic (2*u) (f i) (g j)) (i+j+k) z
  simp only [opposite,show ∀ x, z+x*(i+j+k)*s+u=z+u+x*(i+j+k)*s from
    fun x => by ac_rfl] at a
  rw [a]
  split <;> simp [opposite]

theorem row_key {i h : Nat} (hi : i < h) (x : Nat) :
    (x + (h-i)%h)%h = 0 ↔ x%h = i := by
  rw [Nat.add_mod_mod]
  have hh : 0 < h := by omega
  have he := cancel hh x i (h-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hi),Nat.mod_self,Nat.mod_eq_of_lt hi] at he
  exact he

end MSSC.Shifts
