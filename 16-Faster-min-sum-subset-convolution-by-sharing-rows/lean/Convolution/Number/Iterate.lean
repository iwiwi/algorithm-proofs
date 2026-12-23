module

public import Convolution.Number.Work

@[expose] public section
set_option autoImplicit false

/-! Iteration from the tail of a short list of factors. -/

namespace MSSC
variable {I A B : Type} [Model A] [Model B] {n b : I → Nat} {x : I → A} {l : I → List Nat}

def lastPart (l : List Nat) (j : Nat) := l.drop (l.length-j)
def prependAt (l : List Nat) (j : Nat) := (lastPart l (j+1)).headD 0

theorem lastPart_succ {l : List Nat} {j : Nat} (h : j < l.length) :
    lastPart l (j+1) = prependAt l j :: lastPart l j := by
  have hl : l.length - (j+1) < l.length := by omega
  unfold prependAt lastPart
  rw [List.drop_eq_getElem_cons hl,show l.length-(j+1)+1 = l.length-j by omega]
  rfl

abbrev Back (l : I → List Nat) := Tick (fun i => (l i).length)
def tailAt (l : I → List Nat) (z : Back l) := lastPart (l z.1) z.2.val
def factorAt (l : I → List Nat) (z : Back l) := prependAt (l z.1) z.2.val

theorem Back.legal {q : Chart} {k : Nat} (z : Back l) (hl : q.legal k (l z.1)) :
    q.legal k (tailAt l z) ∧ factorAt l z ∈ q.primesFor k := by
  have h : q.legal k (lastPart (l z.1) (z.2.val+1)) := hl.of_drop _
  rw [lastPart_succ z.2.isLt] at h
  exact ⟨hl.of_drop _,h _ (List.mem_cons_self ..)⟩

theorem Back.size (z : Back l) : (tailAt l z).length < (l z.1).length := by
  have : z.2.val < (l z.1).length := z.2.isLt
  simp only [tailAt,lastPart,List.length_drop]
  omega

def Known.back (h : Known n x l) (s : I → List Nat → B) :
    let N := fun z : Back l => n z.1
    let X := fun z : Back l => (x z.1,z.2.val,s z.1 (tailAt l z))
    Known N X (tailAt l) × Known N X (factorAt l) := by
  let N := fun z : Back l => n z.1
  let X := fun z : Back l => (x z.1,z.2.val,s z.1 (tailAt l z))
  have ht : Known N X (fun z => l z.1) := (h.pull Sigma.fst).attach _
  have hr : Param N X (fun z => (l z.1).length) := ⟨ht.length.fast,ht.small.length⟩
  have hj : Param N X (fun z => z.2.val) := ⟨(Fast.id _).snd.fst,h.small.length.tick⟩
  have ha := hr.sub hj
  have hb := hr.sub (hj.add (.const _ 1))
  exact ⟨ht.drop ha.fast ha.poly,(ht.drop hb.fast hb.poly).head (.nat _ 0)⟩

def Work.back (s : I → List Nat → B) (h : Known n x l)
    (h₀ : Work n x (fun i => s i []) b)
    (hs : Work (fun z : Back l => n z.1)
      (fun z => (x z.1,z.2.val,s z.1 (tailAt l z)))
      (fun z => s z.1 (factorAt l z :: tailAt l z)) (fun z => b z.1)) :
    Work n x (fun i => s i (l i)) b := by
  let r i j := s i (lastPart (l i) j)
  have h0 : Work n x (fun i => r i 0) b := h₀.change fun _ => by simp [r,lastPart]
  have hh := Work.iterate r h.length.fast h.small.length h0
    (hs.change fun z => by simp only [r,lastPart_succ z.2.isLt,tailAt,factorAt])
  exact hh.change fun _ => by simp [r,lastPart]

theorem Small.prod (h : Small n l) : Small n (fun z => (l z).prod) := by
  obtain ⟨e,he⟩ := h.items
  apply ((Small.pow2 (((Poly.base n).add (.const 2)).pow e)).pow h.length).le
  intro z
  apply prod_below
  intro v hv
  exact Nat.le_trans (bits_pow_bound v)
    (Nat.pow_le_pow_right (by decide) (he ⟨z,v,hv⟩))

def Known.prod (h : Known n x l) :
    Known n x (fun z => (l z).prod) := by
  apply Fast.see _ h.small.prod
  let s (_ : I) (v : List Nat) := v.prod
  apply Work.back s h (Known.nat _ 1).fast
  obtain ⟨ht,hp⟩ := h.back s
  exact (hp.mul ((Fast.id _).snd.snd.see ht.small.prod)).fast.change
    fun z => (List.prod_cons (a := factorAt l z) (l := tailAt l z)).symm

end MSSC
