module

public import Convolution.Flow.Batches

@[expose] public section
set_option autoImplicit false

/-! Serial list evaluation with a common workspace. The children
may have a different work-to-space ratio from the parent. Each returned
list is copied in full and all its bits are charged. -/

namespace MSSC

variable {A B C I : Type} [Model A] [Model B] [Model C] [Sized C]
    {n u v b : I → Nat} {x : I → A} {l : I → List B} {f : I → B → C}

omit [Sized C] in
theorem Renders.packSeries {p : Schedule} {x : A} {l : List B} {ys : List Datum}
    {f : B → C} {u a : Nat} {d : Datum} (hx : fits x d) (hy : Linked l ys)
    (h : ∀ y ∈ l, Renders u p (x,y) (f y) a) :
    ∃ r : List Datum, Linked (l.map f) r ∧ r.length = ys.length ∧
      ∀ y z, (y,z) ∈ ys.zip r → Allowance u p (.pair d y) z a := by
  induction hy with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | @cons y t l r he _ ih =>
    obtain ⟨v,hv,hp⟩ := h y (by simp) (.pair d t) (fits_pair hx he)
    obtain ⟨s,hs,len,g⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨v::s,.cons hv hs,congrArg Nat.succ len,?_⟩
    intro y z h
    rcases List.mem_cons.mp h with heq|hm
    · have e := Prod.mk.inj heq
      rw [e.1,e.2]
      exact hp
    · exact g y z hm

theorem Renders.serial {p : Schedule} {x : A} {l : List B} {f : B → C}
    {u v a b w : Nat}
    (h : ∀ y ∈ l, Renders u p (x,y) (f y) a)
    (hs : ∀ y ∈ l, Sized.size (f y) ≤ w)
    (ht : l.length*((u+1)*a + w + 1)+1 ≤ (v+1)*b)
    (hb : a+l.length*(w+1)+1 ≤ b) :
    Renders v (.serial p) (x,l) (l.map f) b := by
  intro d hd
  obtain ⟨d,_,rfl,hx,⟨ys,rfl,hy⟩⟩ := hd
  change Linked l ys at hy
  obtain ⟨r,g,len,hp⟩ := packSeries hx hy h
  have he : ys.length = l.length := by
    clear hp len g h ht hs hb
    induction hy <;> simp [*]
  refine ⟨.store r,⟨r,rfl,g⟩,.serial len hp ?_ (by rw [he]; exact ht) (by rw [he]; exact hb)⟩
  intro z hz
  obtain ⟨t,hm,ht⟩ := g.item hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
  exact Nat.le_trans (Nat.le_of_eq (Sized.law.width ht).symm) (hs y hy)

def Act.serial
    (h : Act (fun i : AtList l => n i.1) (fun i => u i.1) (fun i => (x i.1,i.2.val))
      (fun i => f i.1 i.2.val) (fun i => b i.1))
    (hc : Within n (fun i => (l i).length*((u i+1)*(b i+1))) (fun i => (v i+1)*b i))
    (sizes : ∃ w : I → Nat, (∀ i, ∀ y ∈ l i, Sized.size (f i y) ≤ w i) ∧
      Within n (fun i => (l i).length*(w i+1)) b) :
    Act n v (fun i => (x i,l i)) (fun i => (l i).map (f i)) b := by
  obtain ⟨p,h⟩ := h
  refine ⟨.serial p,?_⟩
  obtain ⟨w,hs,ho⟩ := sizes
  obtain ⟨d,h⟩ := h
  have ht : Within n (fun i => (l i).length*((u i+1)*((n i+2)^d*(b i+1)) + w i + 1)+1)
      (fun i => (v i+1)*b i) := by
    have he := ho.trans (Within.by_le (b := fun i => (v i+1)*b i)
      (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    apply (((hc.factor (((Poly.base n).add (.const 2)).pow d))).plus he).mono
    intro i
    rw [Nat.add_assoc _ (w i),Nat.mul_add (l i).length]
    exact Nat.le_of_eq (by ac_rfl)
  have hb : Within n (fun i => (n i+2)^d*(b i+1)) b := ⟨d,fun _ => Nat.le_refl _⟩
  obtain ⟨e,g⟩ := Feeds.joint ht (hb.plus ho)
  exact ⟨e,fun i => Renders.serial (fun y hy => h ⟨i,y,hy⟩) (hs i) (g i).1 (g i).2⟩

end MSSC
