module

public import DynamicLIS.MachineStep

@[expose] public section

/-! Exact simulation of a closed computation, even as a subroutine
above an arbitrary stack. Time accounts for allocation and control. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

variable {K : Type} [LT K] [DecidableLT K]
variable {W t u : Nat} {self a b c : Code} {x y z : Value K} {p q : Ref K} {h : Heap K}

theorem Exec.run (e : Exec W self a x y t) (hp : At h p x) (l : List (Cont K)) :
    ∃ g q, advance ⟨h,l,.run self a p⟩ t=⟨g,l,.ret q⟩ ∧ Keeps h g ∧ At g q y := by
  induction e generalizing h p l with
  | op o _ => exact ⟨h,_,by rw [advance,step,advance],Keeps.refl h,o.refines hp⟩
  | @seq s a b x y z t u _ _ ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ih hp (.next s b::l)
    obtain ⟨g',r',he',hg',hr'⟩ := ij hr l
    refine ⟨_,_,?_,hg.trans hg',hr'⟩
    rw [show t+u+2=t+(u+1)+1 by omega,advance,step,advance_add,he,advance,step,he']
  | @pair s a b x y z t u _ _ ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ih hp (.right s b p::l)
    obtain ⟨g',r',he',hg',hr'⟩ := ij (hp.keep hg) (.collect r::l)
    refine ⟨_,_,?_,(hg.trans hg').trans (g'.keeps r r'),(hr.keep hg').push hr'⟩
    rw [show t+u+3=t+((u+1)+1)+1 by omega,advance,step,advance_add,he,
      advance,step,advance_add,he',advance,step]
    rfl
  | @yes s a b c x y z t u _ ht _ ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ih hp (.branch s b c p::l)
    obtain ⟨g',r',he',hg',hr'⟩ := ij (hp.keep hg) l
    refine ⟨_,_,?_,hg.trans hg',hr'⟩
    rw [show t+u+2=t+(u+1)+1 by omega,advance,step,advance_add,he,
      advance,step,hr.truth,ht,ite_eq_left rfl,he']
  | @no s a b c x y z t u _ ht _ ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ih hp (.branch s b c p::l)
    obtain ⟨g',r',he',hg',hr'⟩ := ij (hp.keep hg) l
    refine ⟨_,_,?_,hg.trans hg',hr'⟩
    rw [show t+u+2=t+(u+1)+1 by omega,advance,step,advance_add,he,
      advance,step,hr.truth,ht,ite_eq_right Bool.false_ne_true,he']
  | fix _ ih | again _ ih => rw [advance,step];exact ih hp l

theorem Runs.run (e : Runs W self a x y t) (hp : At h p x) :
    let reg : State K := ⟨h,[],.run self a p⟩
    (∃ g q,advance reg t=⟨g,[],.ret q⟩ ∧ Keeps h g ∧ At g q y) ∧
    ∀ i,i≤t → (advance reg i).space ≤ 2*h.used+6+5*t ∧
      (advance reg i).mem.used ≤ h.used+t := by
  obtain ⟨k,hk,ht⟩ := e
  obtain ⟨g,q,he,hg,hq⟩ := hk.run hp []
  refine ⟨⟨g,q,?_,hg,hq⟩,?_⟩
  · rw [show t=k+(t-k) by omega,advance_add,he]
    exact halted rfl _
  · intro i hi
    obtain ⟨_,hb,hs⟩ := advance_bound (K:=K) ⟨h,[],.run self a p⟩ i
    simp only [State.space,List.length_nil] at hs ⊢
    exact ⟨by omega,Nat.le_trans hb (Nat.add_le_add_left hi _)⟩

theorem Runs.deterministic (e : Runs W self a x y t) (e' : Runs W self a x z u)
    (hp : At h p x) : y=z := by
  obtain ⟨g,q,he,_,hq⟩ := ((e.weaken (Nat.le_max_left t u)).run hp).1
  obtain ⟨g',r,he',_,hr⟩ := ((e'.weaken (Nat.le_max_right t u)).run hp).1
  rw [he] at he'
  cases he'
  exact hq.unique hr

end DynamicLIS.Machine
