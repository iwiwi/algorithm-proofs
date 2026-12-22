module
public import Planar.SBands

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QBox QOrder
open scoped Classical

theorem rectangles_length {p : Plane} {b : Bands p} {X Y : List Nat} {k : Nat}
    (a : Data b X Y) (q : Block Y id k) :
    (QBox.rectangles b k X Y).length ≤ 3+6*k*(pass b X Y).length := by
  induction k generalizing X Y with
  | zero => simp [QBox.rectangles,levels]
  | succ k ih =>
    rw [QBox.rectangles];dsimp only;split
    · simp [levels]
    · rename_i u
      have lo := List.length_pos_iff.mpr u
      have t := Nat.add_le_add
        (ih (a.sub (pass_sub b (Y:=Y)) inside_left) (left_block q))
        (ih (a.sub (pass_sub b (Y:=Y)) inside_right) (right_block q))
      have p := Nat.mul_le_mul_left (6*k) (a.splits q)
      rw [Nat.mul_add] at p
      rw [List.length_append,List.length_append,show (levels b X Y).length = 3 from rfl,
        Nat.mul_succ,Nat.add_mul]
      omega

namespace Bands
variable {I : Type} {G : Ctx I} {n m h : I → Nat} {X Y : I → List Nat}
    {p : I → Plane} {b : ∀ i, QBox.Bands (p i)}

structure State (X Y : I → List Nat) (h : I → Nat) where
  i : I
  x : List Nat
  y : List Nat
  k : Nat
  subx : x ⊆ X i
  suby : y ⊆ Y i
  fuel : k ≤ h i
  order : Block y id k

noncomputable def pending (b : ∀ i, QBox.Bands (p i)) (v : State X Y h) :=
  pass (b v.i) v.x v.y
noncomputable def more (b : ∀ i, QBox.Bands (p i)) (v : State X Y h) :=
  decide (0 < v.k) && !(pending b v).isEmpty

abbrev Live (b : ∀ i, QBox.Bands (p i)) (X Y : I → List Nat) (h : I → Nat) :=
  {v : State X Y h // more b v = true}

theorem yes (v : Live b X Y h) : 0 < v.val.k ∧ pending b v.val ≠ [] := by
  simpa [more] using v.property
theorem order (v : Live b X Y h) : Block v.val.y id (v.val.k-1+1) := by
  rw [Nat.sub_add_cancel (yes v).1];exact v.val.order

noncomputable def l (v : Live b X Y h) : State X Y h :=
  ⟨v.val.i,pending b v.val,QBox.left v.val.y (v.val.k-1),v.val.k-1,
    List.Subset.trans (pass_sub _) v.val.subx,
    List.Subset.trans inside_left v.val.suby,
    Nat.le_trans (Nat.sub_le ..) v.val.fuel,left_block (order v)⟩

noncomputable def r (v : Live b X Y h) : State X Y h :=
  ⟨v.val.i,pending b v.val,QBox.right v.val.y (v.val.k-1),v.val.k-1,
    List.Subset.trans (pass_sub _) v.val.subx,
    List.Subset.trans inside_right v.val.suby,
    Nat.le_trans (Nat.sub_le ..) v.val.fuel,right_block (order v)⟩

def charge (v : State X Y h) := v.x.length+v.y.length
noncomputable def cost (b : ∀ i, QBox.Bands (p i)) (v : State X Y h) :=
  charge v + 1 + 2*v.k*(2*(pending b v).length+v.y.length)

theorem pay (t : ∀ i, Data (b i) (X i) (Y i)) (v : Live b X Y h) :
    charge v.val+1+cost b (l v)+cost b (r v) ≤ cost b v.val := by
  let k := v.val.k-1
  have p := ((t v.val.i).sub v.val.subx v.val.suby).splits (order v)
  have z : 2*(pending b (l v)).length+(l v).y.length+
      (2*(pending b (r v)).length+(r v).y.length) ≤ 2*(pending b v.val).length+v.val.y.length := by
    have := sum_length v.val.y (v.val.k-1)
    simp only [pending,l,r];omega
  have q := Nat.mul_le_mul_left (2*k) z
  rw [Nat.mul_add _ (2*(pending b (l v)).length+(l v).y.length)] at q
  have y : charge (l v) + charge (r v) = 2*(pending b v.val).length+v.val.y.length := by
    have := sum_length v.val.y (v.val.k-1)
    simp only [charge,l,r];omega
  have a := List.length_pos_iff.mpr (yes v).2
  have e : 2*v.val.k = 2*k+2 := by have := (yes v).1;unfold k;omega
  simp only [cost,show (l v).k = k from rfl,show (r v).k = k from rfl,e]
  rw [Nat.add_mul];omega

theorem cap (v : State X Y h) (b : ∀ i, QBox.Bands (p i)) :
    cost b v ≤ (1+2*v.k*2)*(charge v+1) := by
  have p : (pending b v).length ≤ v.x.length := List.length_filter_le ..
  have q := Nat.mul_le_mul_left (2*v.k)
    (show 2*(pending b v).length+v.y.length ≤ 2*(charge v+1) by unfold charge;omega)
  unfold cost
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2*v.k)]
  exact Nat.add_le_add_left q _

noncomputable def boxes (b : ∀ i, QBox.Bands (p i)) (v : State X Y h) :=
  QBox.rectangles (b v.i) v.k v.x v.y

theorem join (v : Live b X Y h) :
    levels (b v.val.i) v.val.x v.val.y ++ (boxes b (l v) ++ boxes b (r v)) = boxes b v.val := by
  have t := (yes v).2
  unfold pending at t
  unfold boxes
  conv => rhs;rw [←Nat.sub_add_cancel (yes v).1,QBox.rectangles,ite_eq_right t]
  rfl

theorem leaf (v : State X Y h) (w : more b v = false) :
    levels (b v.i) v.x v.y = boxes b v := by
  unfold boxes
  cases k : v.k with
  | zero => rfl
  | succ j =>
    simp [more,k,pending] at w
    rw [QBox.rectangles,ite_eq_left w]

theorem leftLength (t : ∀ i, Data (b i) (X i) (Y i)) (v : Live b X Y h) :
    (boxes b (l v)).length ≤ (3+6*v.val.k)*(charge v.val+1) := by
  have a : (pending b (l v)).length ≤ (l v).x.length := List.length_filter_le ..
  have y : (l v).x.length ≤ v.val.x.length := List.length_filter_le ..
  refine Nat.le_trans (rectangles_length
    ((t _).sub (l v).subx (l v).suby) (l v).order) ?_
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.sub_le v.val.k 1)) (Nat.le_trans a y)
  change 6*(l v).k*(pending b (l v)).length ≤ _ at q
  simp only [charge,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  unfold pending at q
  omega

end Bands
end Planar.SCPU.Ctx
