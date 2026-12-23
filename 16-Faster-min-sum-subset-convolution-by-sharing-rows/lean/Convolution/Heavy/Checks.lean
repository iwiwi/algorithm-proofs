module

public import Convolution.Heavy.Prefix

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A serial filter. A call may spend s² work units, although the list
cost charged to the parent is only s per item, plus the workspace. -/

namespace MSSC.Heavy

variable {A B I : Type} [Model A] [Model B] [Sized B]
    {n b s v : I → Nat} {x : I → A} {l : I → List B} {f : I → B → Bool}

def checks
    (g : Work (fun i : AtList l => n i.1) (fun i => (x i.1,i.2.val))
      (fun i => f i.1 i.2.val) (fun i => s i.1*s i.1))
    (hp : ∀ i, 0 < s i) (hv : ∀ i, s i ≤ v i+1)
    (hz : ∀ i, 0 < b i) (hc : Within n (fun i => s i*s i) b)
    (ht : Within n (fun i => (l i).length*s i) b)
    (small : ShortRows n l) :
    Act n v (fun i => (x i,l i)) (fun i => (l i).filter (f i)) b := by
  let m i a := if f i a then [a] else []
  have count : Within n (fun i => (l i).length) b := ht.mono
    (fun i => Nat.le_mul_of_pos_right _ (hp i))
  have u : Act n v (fun i => (x i,l i)) (fun i => (l i).map (m i)) b := by
    refine serial (c:=fun i => s i*s i) ?_ hc (serial_price hp hp hv hz ht) ?_
    · have h := (Fast.id (n:=fun i : AtList l => n i.1)
        (fun i => ((x i.1,i.2.val),f i.1 i.2.val)))
      exact g.keep.finish (h.snd.choose (h.fst.snd.cons (Fast.nil _ _)) (Fast.nil _ _))
    · obtain ⟨e,he⟩ := small
      refine ⟨fun i => (n i+2)^e + 2,?_,count.factor
        (((((Poly.base n).add (.const 2)).pow e).add (.const 2)).add (.const 1))⟩
      intro i a ha
      have h : Sized.size a ≤ (n i+2)^e := he ⟨i,a,ha⟩
      change mass (m i a) (fun z => Sized.size z+1) + 1 ≤ _
      unfold m
      split <;> simp only [mass_cons,mass_nil] <;> omega
  have w : Within n (fun i => mass ((l i).map (m i)) (fun a => a.length+1)) b := by
    apply (count.factor (.const 2)).mono
    intro i
    rw [mass_map]
    apply mass_bound
    intro a _
    unfold m
    split <;> simp
  apply (u.thenDo (((Work.flatten _).budget w).act _)).change
  intro i
  induction l i with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,ih]
    cases h : f i a <;> simp [m,h]

end MSSC.Heavy
