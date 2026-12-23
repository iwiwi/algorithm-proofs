module

public import Convolution.Peak.Serial

@[expose] public section
set_option autoImplicit false

namespace MSSC.ScheduledList
variable {I A B C : Type} [Model A] [Model B] [Model C] [Sized C]
    {n u v b d : I → Nat} {x : I → A} {l : I → List B} {f : I → B → List C}

def serialFlat (h : ScheduledList n v x l b)
    (g : ScheduledList (fun i : AtList l => n i.1) (fun i => u i.1)
      (fun i => (x i.1,i.2.val)) (fun i => f i.1 i.2.val) (fun i => b i.1))
    (hs : ShortRows (fun i : AtList l => n i.1) (fun i => f i.1 i.2.val))
    (hl : ∀ i, ∀ y ∈ l i, (f i y).length = d i)
    (hc : Within n (fun i => (l i).length*((u i+1)*(b i+1))) (fun i => (v i+1)*b i))
    (ho : Within n (fun i => (l i).length*d i) b) :
    ScheduledList n v x (fun i => (l i).flatMap (f i)) b := by
  have he : Within n (fun i => ((l i).flatMap (f i)).length) b := by
    apply ho.mono
    intro i
    rw [length_bind]
    exact mass_bound (fun y hy => Nat.le_of_eq (hl i y hy))
  refine ⟨?_,he⟩
  have sizes : ∃ w : I → Nat,
      (∀ i, ∀ y ∈ l i, Sized.size (f i y) ≤ w i) ∧
      Within n (fun i => (l i).length*(w i+1)) b := by
    obtain ⟨k,hk⟩ := hs
    let m i := (n i+2)^k+1
    refine ⟨fun i => d i*m i+1,?_,?_⟩
    · intro i y hy
      change mass (f i y) (fun z => Sized.size z + 1) + 1 ≤ _
      apply Nat.add_le_add_right
      rw [← hl i y hy]
      exact mass_bound fun z hz => Nat.succ_le_succ (hk ⟨⟨i,y,hy⟩,z,hz⟩)
    · apply (((ho.factor ((((Poly.base n).add (.const 2)).pow k).add (.const 1))).add h.count).add
        h.count).mono
      intro i
      simp only [Nat.mul_add,Nat.mul_one,m,Nat.mul_assoc,Nat.add_assoc]
      exact Nat.le_refl _
  have a := h.code.save (Act.serial (l := l) (f := f) g.code hc sizes)
  apply (a.thenDo (((Work.flatten (fun i => (l i).map (f i))).budget ?_).act v)).change
  · intro i; simp [List.flatMap_def]
  simp only [mass_map,mass_add,mass_const,Nat.mul_one]
  apply Within.trans _ (h.count.add he)
  apply Within.by_le
  intro i
  rw [length_bind,List.length_map,Nat.add_comm]
  exact Nat.le_refl _

end MSSC.ScheduledList
