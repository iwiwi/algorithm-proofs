module

public import RangeMode.PatchCost
public import RangeMode.Footprint
public import RangeMode.Digits

@[expose] public section

/-! A finite forbidden-rectangle bound, with a lossless decomposition
of the full grid into pairs of digit fibers. -/
namespace RangeMode.Corner
open Probe Patch Digits

def Free (m : Nat) (F : Nat → Nat → Bool) : Prop :=
  ∀ x < m, ∀ y < m, ∀ u < m, ∀ v < m,
    F x y = true → F x v = true → F u y = true → F u v = true → x = u ∨ y = v

theorem sum_times (n c : Nat) (f : Nat → Nat) :
    total n (fun i => f i*c) = total n f*c := by
  simp only [Nat.mul_comm _ c,total_scale]

theorem sum_square (n : Nat) (f : Nat → Nat) :
    (total n f)^2 = square n (fun i j => f i*f j) := by
  simp only [square,total_scale,sum_times,Nat.pow_two]

theorem diagonal {n i : Nat} (_hi : i < n) :
    total n (fun j => if j = i then n else 0) ≤ n := by
  have h := total_single (n := n) (f := fun j => decide (j = i)) (by
    intro j _ k _ hx hy; simp at hx hy; omega)
  have hh := Nat.mul_le_mul_left n h
  rw [← total_scale,Nat.mul_one] at hh
  apply Nat.le_trans _ hh
  apply total_le; intro j _
  by_cases e : j = i <;> simp [bit,e]

theorem collision {m : Nat} {F : Nat → Nat → Bool} (h : Free m F) :
    total m (fun y => (total m (fun x => bit (F x y)))^2) ≤ 2*m^2 := by
  have hc : ∀ x < m, ∀ u < m,
      total m (fun y => bit (F x y)*bit (F u y)) ≤ 1 + if u = x then m else 0 := by
    intro x hx u hu
    by_cases e : u = x
    · rw [ite_eq_left e]
      have ha : total m (fun y => bit (F x y)*bit (F u y)) ≤ m*1 :=
        total_bound (fun y _ => by cases hb : F x y <;> cases hd : F u y <;> decide)
      omega
    rw [ite_eq_right e,Nat.add_zero]
    simp only [← bit_and]
    apply total_single
    intro y hy v hv ha hb
    obtain ⟨h1,h2⟩ := Bool.and_eq_true _ _ |>.mp ha
    obtain ⟨h3,h4⟩ := Bool.and_eq_true _ _ |>.mp hb
    exact (h x hx y hy u hu v hv h1 h3 h2 h4).resolve_left (Ne.symm e)
  simp only [sum_square,← square_flip]
  apply Nat.le_trans (square_le hc)
  have hb : total m (fun x => total m fun u => if u = x then m else 0) ≤ m*m :=
    total_bound fun _ hx => diagonal hx
  rw [square_add,square_const]
  change _ + total m (fun x => total m fun u => if u = x then m else 0) ≤ _
  rw [Nat.pow_two]
  omega

theorem free_bound {m w : Nat} {F : Nat → Nat → Bool} (h : Free m F) (hw : w^2 ≤ m) :
    w * square m (fun x y => bit (F x y)) ≤ 2*m^2 := by
  let f := fun y => total m (fun x => bit (F x y))
  have hh := total_le (n := m) (f := fun y => 2*w*f y)
    (g := fun y => w^2+(f y)^2) (fun y _ => (square_gap w (f y)).1)
  rw [total_scale,total_add,total_const,Nat.mul_assoc] at hh
  have hc : total m (fun y => (f y)^2) ≤ 2*m^2 := collision h
  have hm : m*w^2 ≤ m^2 := by rw [Nat.pow_two m]; exact Nat.mul_le_mul_left _ hw
  unfold square
  rw [total_flip m m]
  change w * total m f ≤ _
  omega

theorem grid_total (a b : Nat) (f : Nat → Nat) :
    total (a*b) f = total a (fun i => total b (fun j => f (pair b i j))) := by
  induction a with
  | zero => simp [total]
  | succ a ih =>
    rw [Nat.succ_mul,Mix.total_plus,ih,total]
    rfl

def along (m low upper base x : Nat) := pair low (pair m upper x) base

theorem fiber_total {n hi m low : Nat} (hn : n = hi*m*low) (f : Nat → Nat) :
    total n f = total hi (fun a => total low (fun b =>
      total m (fun x => f (along m low a b x)))) := by
  rw [hn,grid_total,grid_total]
  exact total_congr (fun _ _ => total_flip _ _ _)

theorem fiber_bound {q a b m r s w : Nat} {F : Nat → Nat → Bool}
    (ha : q = a*m*r) (hb : q = b*m*s) (hw : w^2 ≤ m)
    (h : ∀ i < a, ∀ j < r, ∀ k < b, ∀ l < s,
      Free m (fun x y => F (along m r i j x) (along m s k l y))) :
    w * square q (fun x y => bit (F x y)) ≤ 2*q^2 := by
  have he : w * square q (fun x y => bit (F x y)) ≤ a*(r*(b*(s*(2*m^2)))) := by
    unfold square
    rw [fiber_total ha,← total_scale]
    apply total_bound
    intro i hi
    rw [← total_scale]
    apply total_bound
    intro j hj
    let f := fun x y => bit (F (along m r i j x) y)
    change w * total m (fun x => total q (f x)) ≤ _
    rw [total_flip m q,fiber_total hb,← total_scale]
    apply total_bound
    intro k hk
    rw [← total_scale]
    apply total_bound
    intro l hl
    rw [total_flip m m]
    exact free_bound (h i hi j hj k hk l hl) hw
  apply Nat.le_trans he
  rw [Nat.pow_two q]
  have eq : q*q = (a*m*r)*(b*m*s) := by rw [← ha,← hb]
  rw [eq,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end RangeMode.Corner
