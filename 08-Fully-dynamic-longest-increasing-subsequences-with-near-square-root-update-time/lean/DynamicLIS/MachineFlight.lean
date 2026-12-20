module

public import DynamicLIS.MachineGuard

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Machine

variable {K : Type} {x y z : Value K} {p q r : Ref K}
  {i j k n m W t u : Nat} {self a b c : Code}
  {h g : Heap K} {s s' s'' : State K} {l : List (Cont K)} {rom : List Code}

variable [LT K] [DecidableLT K]

theorem Exec.prefix (e : Exec W self a x y t) (hp : At h p x) (hx : Fits W x)
    (l : List (Cont K)) : Prefix W ⟨h,l,.run self a p⟩ t := by
  induction e generalizing h p l with
  | op o hw => exact Prefix.one rfl ((o.refines hp).sized (o.ok hx hw))
  | @seq s a b x y z t u ea eb ih ij =>
    obtain ⟨g,r,he,_,hr⟩ := ea.run hp (.next s b::l)
    rw [show t+u+2=t+(u+1)+1 by omega]
    refine Prefix.enter rfl trivial ?_
    rw [step]
    apply (ih hp hx (.next s b::l)).comp he
    refine Prefix.enter rfl trivial ?_
    rw [step]
    exact ij hr (ea.safe hx) _
  | @pair s a b x y z t u ea eb ih ij =>
    obtain ⟨g,r,he,hg,_⟩ := ea.run hp (.right s b p::l)
    obtain ⟨g',r',he',_,_⟩ := eb.run (hp.keep hg) (.collect r::l)
    rw [show t+u+3=t+((u+1)+1)+1 by omega]
    refine Prefix.enter rfl trivial ?_
    rw [step]
    apply (ih hp hx (.right s b p::l)).comp he
    refine Prefix.enter rfl trivial ?_
    rw [step]
    apply (ij (hp.keep hg) hx (.collect r::l)).comp he'
    exact Prefix.one rfl trivial
  | @yes s a b c x y z t u ea ht eb ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ea.run hp (.branch s b c p::l)
    rw [show t+u+2=t+(u+1)+1 by omega]
    refine Prefix.enter rfl trivial ?_
    rw [step]
    apply (ih hp hx (.branch s b c p::l)).comp he
    refine Prefix.enter rfl trivial ?_
    rw [step,hr.truth,ht,ite_eq_left rfl]
    exact ij (hp.keep hg) hx _
  | @no s a b c x y z t u ea ht ec ih ij =>
    obtain ⟨g,r,he,hg,hr⟩ := ea.run hp (.branch s b c p::l)
    rw [show t+u+2=t+(u+1)+1 by omega]
    refine Prefix.enter rfl trivial ?_
    rw [step]
    apply (ih hp hx (.branch s b c p::l)).comp he
    refine Prefix.enter rfl trivial ?_
    rw [step,hr.truth,ht,ite_eq_right Bool.false_ne_true]
    exact ij (hp.keep hg) hx _
  | fix _ ih | again _ ih =>
    refine Prefix.enter rfl trivial ?_
    rw [step]
    exact ih hp hx _

/-- Exact completion time. Before this time execution is active.
The stack, registers, code addresses and heap are valid throughout. -/
structure Flight (W : Nat) (rom : List Code) (s : State K) (t : Nat) (g : Heap K)
    (q : Ref K) : Prop where
  active : ∀ i,i<t → (advance s i).done=false
  valid : ∀ i,i≤t → Valid W rom (advance s i)
  finish : advance s t=⟨g,[],.ret q⟩
  used : g.used≤s.mem.used+t

theorem Runs.flight (e : Runs W self a x y t) (hp : At h p x)
    (hh : Clean W h) (hs : Sized W h.used p) (hr : Known rom self) (ha : Known rom a) :
    ∃ u g q,u≤t ∧ Flight W rom ⟨h,[],.run self a p⟩ u g q ∧ At g q y ∧
      Clean W g ∧ Sized W g.used q := by
  obtain ⟨u,hu,ht⟩ := e
  obtain ⟨g,q,he,_,hq⟩ := hu.run hp []
  have hpre := hu.prefix hp (hp.fits hh hs) []
  have hv : Valid W rom ⟨h,[],.run self a p⟩ :=
    ⟨hh,(fun _ hc => by cases hc),hr,ha,hs⟩
  have hf := hpre.clean hv (Nat.le_refl u)
  have hb := (advance_bound (K:=K) ⟨h,[],.run self a p⟩ u).2.1
  rw [he] at hf hb
  exact ⟨u,g,q,ht,⟨fun i hi => (hpre.good i hi).1,fun _ hi => hpre.clean hv hi,he,hb⟩,
    hq,hf.heap,hf.ctrl⟩

end DynamicLIS.Machine
