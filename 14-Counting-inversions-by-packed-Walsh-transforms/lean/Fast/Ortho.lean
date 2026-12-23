module

public import Fast.Focus

@[expose] public section
namespace Fast
open Mat

/-- A change of address coordinates preserving the binary dot product. -/
structure Ortho (D : Type) [Fintype D] where
  e : Equiv.Perm (Bits D)
  add : ∀ x y, e (x+y) = e x + e y
  iso : ∀ x y, dot (e x) (e y) = dot x y

variable {D I F : Type} [Fintype D] [Field F]

def unitBit [DecidableEq D] (j : D) : Bits D := fun i => if i=j then 1 else 0

@[simp] theorem unit_apply [DecidableEq D] (j : D) (x : Bits D) : dot (unitBit j) x = x j := by
  simp [dot,unitBit,ite_mul]

@[simp] theorem unit_apply' [DecidableEq D] (j : D) (x : Bits D) : dot x (unitBit j) = x j :=
  (dot_comm x _).trans (unit_apply j x)

def vmul (a : Bit) (x : Bits D) : Bits D := fun i => a * x i

omit [Fintype D] in
@[simp] theorem vzero (x : Bits D) : vmul 0 x = 0 := by ext; simp [vmul]
omit [Fintype D] in
@[simp] theorem vone (x : Bits D) : vmul 1 x = x := by ext; simp [vmul]

theorem dot_vmul (a : Bit) (x y : Bits D) : dot (vmul a x) y = a * dot x y := by
  rcases bit_alt a with rfl|rfl <;> simp

theorem dot_vmul' (a : Bit) (x y : Bits D) : dot x (vmul a y) = a * dot x y := by
  rcases bit_alt a with rfl|rfl <;> simp

namespace Ortho

def trans (s t : Ortho D) : Ortho D :=
  ⟨s.e.trans t.e,fun x y => by simp [s.add,t.add],fun x y => by simp [t.iso,s.iso]⟩

theorem zero (s : Ortho D) : s.e 0 = 0 := by
  simpa using s.add 0 0

theorem vm (s : Ortho D) (a : Bit) (x : Bits D) : s.e (vmul a x) = vmul a (s.e x) := by
  rcases bit_alt a with rfl|rfl <;> simp [s.zero]

def reflect (a : Bits D) (ha : dot a a = 0) : Ortho D :=
  let f := fun x => x + vmul (dot a x) a
  have hf : Function.Involutive f := by
    intro x
    simp [f,dot_add_right,dot_vmul',ha,add_assoc]
  ⟨Function.Involutive.toPerm f hf,
    fun x y => by
      change f (x+y) = f x + f y
      ext
      simp only [f,Pi.add_apply,vmul,dot_add_right]
      ring,
    fun x y => by
      change dot (f x) (f y) = _
      simp only [f,dot_add,dot_add_right,dot_vmul,dot_vmul',ha,mul_zero,add_zero]
      rw [dot_comm x a,mul_comm (dot a y),add_assoc,bit_twice,add_zero]⟩

def point [DecidableEq D] (j : D) (d : Bits D) (hd : dot d d = 1) : Ortho D :=
  reflect (unitBit j + d) (by
    rw [dot_add,dot_add_right,dot_add_right,hd,unit_apply,unit_apply,unit_apply']
    simp only [unitBit,ite_true]
    rw [add_comm _ (1:Bit),bit_twice])

theorem point_apply [DecidableEq D] (j : D) (d : Bits D)
    (hd : dot d d = 1) (hz : d j = 0) :
    (point j d hd).e (unitBit j) = d := by
  change unitBit j + vmul (dot (unitBit j + d) (unitBit j)) (unitBit j + d) = _
  rw [unit_apply',Pi.add_apply,hz,add_zero,show unitBit j j = 1 by simp [unitBit],
    vone,← add_assoc,bits_twice,zero_add]

/-- The symmetric shear removes the common indicator from one side only. -/
def shear (a u : Bits D) (ha : dot a a = 0) (hu : dot u u = 0)
    (hau : dot a u = 0) : Ortho D :=
  let f := fun x => x + (vmul (dot a x) u + vmul (dot u x) a)
  have hua : dot u a = 0 := by rw [dot_comm,hau]
  have hf : Function.Involutive f := by
    intro x
    change x + _ + _ = x
    have ha' : dot a (f x) = dot a x := by simp [f,dot_add_right,dot_vmul',ha,hau]
    have hu' : dot u (f x) = dot u x := by simp [f,dot_add_right,dot_vmul',hu,hua]
    change x + _ + (vmul (dot a (f x)) u + vmul (dot u (f x)) a) = x
    rw [ha',hu',add_assoc,bits_twice,add_zero]
  ⟨Function.Involutive.toPerm f hf,
    fun x y => by
      change f (x+y) = f x + f y
      ext
      simp only [f,Pi.add_apply,vmul,dot_add_right]
      ring,
    fun x y => by
      change dot (f x) (f y) = _
      simp only [f,dot_add,dot_add_right,dot_vmul,dot_vmul',ha,hu,hau,hua,mul_zero,add_zero]
      rw [dot_comm x a,dot_comm x u]
      calc
        _ = dot x y + ((dot a x * dot u y + dot u x * dot a y) +
            (dot a x * dot u y + dot u x * dot a y)) := by ring
        _ = _ := by rw [bit_twice,add_zero]⟩

def lanes (D I : Type) : (D → Axis I) ≃ (I → Axis D) where
  toFun x i := (fun d => (x d).1 i,fun d => (x d).2 i)
  invFun y d := (fun i => (y i).1 d,fun i => (y i).2 d)
  left_inv _ := rfl
  right_inv _ := rfl

def lift (s : Ortho D) (I : Type) : Equiv.Perm (D → Axis I) :=
  (((lanes D I).trans (Equiv.arrowCongr (Equiv.refl I)
    (Equiv.prodCongr s.e s.e))).trans (lanes D I).symm)

theorem lift_apply (s : Ortho D) (x : D → Axis I) (d : D) :
    s.lift I x d = (fun i => s.e (fun c => (x c).1 i) d,
      fun i => s.e (fun c => (x c).2 i) d) := rfl

theorem lift_add (s : Ortho D) (x y : D → Axis I) :
    s.lift I (x+y) = s.lift I x + s.lift I y := by
  ext d i <;> exact congrFun (s.add _ _) d

theorem lift_trans (s t : Ortho D) (I : Type) :
    (s.trans t).lift I = (s.lift I).trans (t.lift I) := rfl

theorem lift_ip [Fintype I] (s : Ortho D) (x y : D → Axis I) :
    ∑ d, ip (s.lift I x d) (s.lift I y d) = ∑ d, ip (x d) (y d) := by
  have h (a b : D → Bits I) :
      ∑ d, dot (fun i => s.e (fun c => a c i) d) (fun i => s.e (fun c => b c i) d)
        = ∑ d, dot (a d) (b d) := by
    simp only [dot]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun d i => a d i * b d i)]
    exact Fintype.sum_congr _ _ fun i => s.iso (fun c => a c i) (fun c => b c i)
  simp only [ip,lift_apply,Finset.sum_add_distrib]
  rw [h (fun c => (x c).1) (fun c => (y c).1),h (fun c => (x c).1) (fun c => (y c).2),
    h (fun c => (x c).2) (fun c => (y c).1)]

theorem lift_axis [Fintype I] [DecidableEq I] (s : Ortho D) :
    re (power D (axisH F I)) (s.lift I) (s.lift I) = power D (axisH F I) := by
  funext y x
  simp only [re,power,tensor,axisH,Finset.prod_mul_distrib,← chi_sum,s.lift_ip]

end Ortho
end Fast
