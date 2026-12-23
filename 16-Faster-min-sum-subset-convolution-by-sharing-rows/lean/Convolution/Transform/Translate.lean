module

public import Convolution.Transform.Base

@[expose] public section
set_option autoImplicit false

/-! Rotating the two inputs rotates their cyclic product by the sum
of the rotation amounts. This holds for any positive length. -/

namespace MSSC.Shifts

theorem cancel {m : Nat} (hm : 0 < m) (a b t : Nat) :
    (a+t)%m = (b+t)%m ↔ a%m=b%m := by
  constructor
  · intro h
    have he := congrArg (fun x => (x+(m-t%m))%m) h
    simp only [Nat.mod_add_mod, Nat.add_assoc] at he
    have rem : (t+(m-t%m))%m = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hm)),Nat.mod_self]
    rw [Nat.add_mod,rem,Nat.add_zero,Nat.mod_mod,Nat.add_mod b,rem,Nat.add_zero,Nat.mod_mod] at he
    exact he
  · intro h
    rw [Nat.add_mod,h,← Nat.add_mod]

theorem rotate {m : Nat} (hm : 0 < m) (t : Nat) (f : Nat → Int) :
    total (List.range m) (fun i => f ((i+t)%m)) = total (List.range m) f := by
  apply total_relabel List.nodup_range List.nodup_range
  · intro i hi j hj
    rw [cancel hm,Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt (List.mem_range.mp hj)]
    exact id
  intro j
  constructor
  · intro h
    refine ⟨(j + (m-t%m))%m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩
    rw [Nat.mod_add_mod,Nat.add_assoc]
    have rem : (m-t%m+t)%m = 0 := by
      rw [← Nat.add_mod_mod, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hm)),Nat.mod_self]
    rw [Nat.add_mod,rem,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (List.mem_range.mp h)]
  · rintro ⟨i,_,rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ hm)

theorem translate {m : Nat} (hm : 0 < m) (f g : Nat → Int) (x y z : Nat) :
    cyclic m (fun u => f ((u+x)%m)) (fun v => g ((v+y)%m)) (z%m) =
      cyclic m f g ((z+x+y)%m) := by
  unfold cyclic
  conv => rhs; rw [← rotate hm x]
  apply total_congr
  intro i _
  conv => rhs; rw [← rotate hm y]
  apply total_congr
  intro j _
  rw [Nat.add_mod_mod,Nat.mod_add_mod,show i+x+(j+y)=i+j+(x+y) by ac_rfl,
    Nat.add_assoc z]
  simp only [cancel hm]

theorem exchange {A B C D : Type} (a : List A) (b : List B) (c : List C) (d : List D)
    (w : A → B → C → D → Int) :
    total a (fun x => total b (fun y => total c (fun z => total d (w x y z)))) =
    total c (fun z => total d (fun t => total a (fun x => total b (fun y => w x y z t)))) := by
  rw [total_rectangle a b c]
  rw [total_swap b c]
  apply total_congr
  intro z _
  rw [total_swap b a]
  rw [total_rectangle d a b]

/-- The transform reads rows at offsets proportional to the product
of their row and frequency indices. All values are integers. -/
def transform (h m s : Nat) (f : Nat → Nat → Int) (k z : Nat) :=
  total (List.range h) fun i => f i ((z+i*k*s)%m)

theorem transformed_product {m : Nat} (hm : 0 < m) (h s : Nat)
    (f g : Nat → Nat → Int) (k z : Nat) :
    cyclic m (transform h m s f k) (transform h m s g k) (z%m) =
      total (List.range h) (fun i => total (List.range h) (fun j =>
        cyclic m (f i) (g j) ((z+(i+j)*k*s)%m))) := by
  unfold transform
  conv => lhs; unfold cyclic
  simp only [total_mul,total_gate]
  rw [exchange]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  rw [Nat.add_mul, Nat.add_mul,← Nat.add_assoc]
  exact translate hm (f i) (g j) (i*k*s) (j*k*s) z

end MSSC.Shifts
