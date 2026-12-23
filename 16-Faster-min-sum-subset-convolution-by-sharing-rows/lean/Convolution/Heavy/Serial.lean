module

public import Convolution.Heavy.Scale

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A serial map with an explicit allowance per child. The parent
may pay more than a single child's allowance. There is a deep copy
charge for all returned values, including the last one. -/

namespace MSSC.Heavy
open Wide

variable {A B C I : Type} [Model A] [Model B] [Model C] [Sized C]
    {n v b c : I → Nat} {x : I → A} {l : I → List B} {f : I → B → C}

def serial
    (h : Work (fun i : AtList l => n i.1) (fun i => (x i.1,i.2.val))
      (fun i => f i.1 i.2.val) (fun i => c i.1))
    (child : Within n c b)
    (hc : Within n (fun i => (l i).length*(c i+1)) (fun i => (v i+1)*b i))
    (sizes : ∃ w : I → Nat, (∀ i, ∀ y ∈ l i, Sized.size (f i y) ≤ w i) ∧
      Within n (fun i => (l i).length*(w i+1)) b) :
    Act n v (fun i => (x i,l i)) (fun i => (l i).map (f i)) b := by
  obtain ⟨p,h⟩ := h.act (fun _ => 0)
  refine ⟨.serial p,?_⟩
  obtain ⟨w,hs,ho⟩ := sizes
  obtain ⟨d,h⟩ := h
  have ht : Within n (fun i => (l i).length*((0+1)*((n i+2)^d*(c i+1)) + w i + 1)+1)
      (fun i => (v i+1)*b i) := by
    have he := ho.trans (Within.by_le (b := fun i => (v i+1)*b i)
      (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    apply ((hc.factor (((Poly.base n).add (.const 2)).pow d)).plus he).mono
    intro i
    rw [Nat.zero_add,Nat.one_mul,Nat.add_assoc _ (w i),Nat.mul_add (l i).length]
    exact Nat.le_of_eq (by ac_rfl)
  have hb : Within n (fun i => (n i+2)^d*(c i+1)) b :=
    Within.trans ⟨d,fun _ => Nat.le_refl _⟩ child
  obtain ⟨e,g⟩ := Feeds.joint ht (hb.plus ho)
  exact ⟨e,fun i => Renders.serial (fun y hy => h ⟨i,y,hy⟩) (hs i) (g i).1 (g i).2⟩

omit [Model B] in
theorem serial_price {s m : I → Nat}
    (p : ∀ i, 0 < s i) (q : ∀ i, 0 < m i)
    (h : ∀ i, s i ≤ v i + 1)
    (hp : ∀ i, 0 < b i) (bill : Within n (fun i => (l i).length * m i) b) :
    Within n (fun i => (l i).length*(s i*m i+1)) (fun i => (v i+1)*b i) := by
  have t : Within n (fun i => (l i).length*(s i*m i)) (fun i => (v i+1)*b i) := by
    have hv : Within n (fun i => s i) (fun i => v i+1) := .by_le h
    exact (hv.product bill (fun _ => Nat.succ_pos _) hp).mono
        fun _ => Nat.le_of_eq (Nat.mul_left_comm ..)
  apply (t.add t).mono
  intro i
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_pos (p _) (q _)) _)

end MSSC.Heavy
