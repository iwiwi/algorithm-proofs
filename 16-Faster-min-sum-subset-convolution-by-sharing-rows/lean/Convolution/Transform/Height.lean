module

public import Convolution.Transform.Grid

@[expose] public section
set_option autoImplicit false

/-! The row transform halves the height at every level. The proof
index cap bounds representation sizes and is absent from the data. -/

namespace MSSC.Shifts

def applyRows (h m s : Nat) (f : Grid) :=
  array h m (transform h m s (fun i t => f (i,t)))

structure Height where
  cap : Nat
  depth : Nat
  width : Nat
  stride : Nat
  input : Grid
  fit : depth ≤ cap
  room : width ≤ 2^cap
  pos : 0 < width
  eq : 2^depth * stride = width
  bound : ∀ p, (input p).natAbs ≤ 2^cap

namespace Height

variable (a : Height)
def h := 2^a.depth
def steps := a.h * a.width
def data := (a.depth,a.width,a.stride,a.input)
def answer := applyRows a.h a.width a.stride a.input

theorem hp : 0 < a.h := Nat.pow_pos (by decide)
theorem sp : 0 < a.stride := Nat.pos_of_ne_zero fun e =>
  Nat.ne_of_gt a.pos (a.eq.symm.trans (by rw [e,Nat.mul_zero]))
theorem split (hd : 0 < a.depth) : a.h = 2 * 2^(a.depth-1) := by
  unfold h
  conv => lhs; rw [show a.depth = (a.depth-1)+1 by omega,Nat.pow_succ']

theorem shorter (hd : 0 < a.depth) :
    2^(a.depth-1) * (2*a.stride) = a.width := by
  refine Eq.trans ?_ a.eq
  change _ = a.h*a.stride
  rw [a.split hd]; ac_rfl

def child (j : Nat) : Height :=
  if hd : 0 < a.depth then
    ⟨a.cap,a.depth-1,a.width,2*a.stride,
      array (2^(a.depth-1)) a.width (fun i z => a.input (2*i+j,z)),
      Nat.le_trans (Nat.sub_le ..) a.fit,a.room,a.pos,a.shorter hd,
      array_bound fun _ _ _ _ => a.bound _⟩
  else a

theorem child_cap (j : Nat) : (a.child j).cap = a.cap := by
  unfold child; split <;> rfl

theorem child_h (hd : 0 < a.depth) (j : Nat) : (a.child j).h = 2^(a.depth-1) := by
  simp [h,child,hd]

theorem child_width (j : Nat) : (a.child j).width = a.width := by
  unfold child; split <;> rfl

theorem at_child (hd : 0 < a.depth) (j k z : Nat) (hz : z<a.width) :
    let r := 2^(a.depth-1)
    (a.child j).answer (k%r,z) =
    transform r a.width (2*a.stride) (fun i t => a.input (2*i+j,t)) (k%r) z := by
  dsimp only [answer,applyRows]
  rw [child_h a hd,child_width,lookup _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) hz]
  simp only [child,hd,↓reduceDIte,transform]
  apply total_congr
  intro i hi
  exact lookup _ (List.mem_range.mp hi) (Nat.mod_lt _ a.pos)

theorem combine (hd : 0 < a.depth) (k z : Nat) (hz : z<a.width) :
    let r := 2^(a.depth-1)
    (a.child 0).answer (k%r,z) +
      (a.child 1).answer (k%r,(z+k*a.stride)%a.width) =
      transform a.h a.width a.stride (fun i t => a.input (i,t)) k z := by
  dsimp only
  rw [at_child a hd _ _ _ hz,at_child a hd _ _ _ (Nat.mod_lt _ a.pos)]
  simp only [Nat.add_zero]
  have e : (2*2^(a.depth-1))*a.stride=a.width := by rw [← a.split hd]; exact a.eq
  conv => rhs; rw [a.split hd, butterfly e]

theorem singleton (hd : a.depth=0) (k z : Nat) (hz : z<a.width) :
    a.input (0,z) = transform a.h a.width a.stride (fun i t => a.input (i,t)) k z := by
  simp [transform,h,hd,List.range_succ,Nat.mod_eq_of_lt hz]

theorem level (hd : 0 < a.depth) :
    mass (List.range 2) (fun j => (a.child j).steps) ≤ a.steps := by
  unfold steps
  simp only [child_h a hd,child_width,mass_const,List.length_range]
  rw [a.split hd,Nat.mul_assoc]; exact Nat.le_refl _

end Height
end MSSC.Shifts
