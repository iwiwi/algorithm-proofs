module

public import Interval.StepInventory

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem make_ok (h : Heap τ) (w : Params) (x : Point τ) (base : Ptr τ)
    (a b : Window τ) (yes : Bool) :
    let z := Phys.make h w x base a b yes
    Fires (.repair h w x (Phys.initial base) ⟨a,b,none⟩ yes) (erase z)
      (128*z.code.time+4) (64*z.code.high+1) :=
  repair_ok h w x (Phys.initial base) ⟨a,b,none⟩ yes

theorem change_ok (h : Heap τ) (w : Params) (x : Point τ) (m : Two τ) (base : Ptr τ)
    (a b : Window τ) (y : Point τ) (yes : Bool) :
    let z := Phys.change h w x m base a b y yes
    Fires (.repair h w x ⟨m,base⟩ ⟨a,b,some (m.full,y)⟩ yes) (erase z)
      (128*z.code.time+4) (64*z.code.high+1) :=
  repair_ok h w x ⟨m,base⟩ ⟨a,b,some (m.full,y)⟩ yes

theorem construct_ok (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ)
    (xs : Jobs τ) (s : Base τ) :
    let u := Phys.construct w z t h xs s
    Fires (.construct w z t h xs s) (erase u) (160*u.code.time)
      (max (1+xs.length) (80*u.code.high)) := by
  induction t generalizing z h xs s with
  | empty =>
    cases xs <;> rw [Phys.construct] <;> enter_step <;>
      simp only [dispatch,op_construct] <;> stop_step
  | node m x l r il ir =>
    cases xs with
    | nil =>
      rw [Phys.construct]
      enter_step
      simp only [dispatch,op_construct]
      stop_step
    | cons i xs =>
      obtain ⟨len,p⟩ := partition_ok x (i::xs)
      rw [List.length_cons] at len
      rw [Phys.construct]
      enter_step
      simp only [dispatch,op_construct]
      refine invoke p ?_ (by arith_step) (by arith_step)
      rw [resume,k_divide]
      refine invoke (il _ _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_madeL,erase]
      refine invoke (ir _ _ _ _) ?_ (by arith_step) (by arith_step)
      simp only [resume,k_madeR,erase]
      refine invoke (tall_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_height]
      refine invoke (make_ok ..) ?_ (by arith_step) (by arith_step)
      rw [resume,k_makeNode]
      stop_step

end Engine
end Interval.Live
