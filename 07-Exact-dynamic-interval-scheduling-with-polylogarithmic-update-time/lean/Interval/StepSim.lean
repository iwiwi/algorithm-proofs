module

public import Interval.StepWorker

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

theorem refine_start (w : Params) (xs : Jobs τ)
    (localTime : (Phys.start w xs).work ≤ Width.span w.n) :
    Refines w (.start xs) (Phys.start w xs) := by
  let p := Eval.param w
  let v := Phys.opening p.value xs
  let z := Phys.present v p
  have le : z.code.time ≤ (Phys.start w xs).work := by
    simp only [Phys.start,Phys.measure,z,v,p]
    omega
  have sim := refine_run (w:=w) (a:=.start xs) (z:=z) (mid:=v.value.out) (drop:=false)
    (init_ok w xs) (Nat.le_trans le localTime)
  simpa only [Phys.start,p,v,z,Action.old,Action.input,Action.prior,
    (Eval.param_ok w).eq,Bool.false_eq_true,ite_false] using sim

theorem refine_edit (w : Params) (s : State τ) (e : Edit τ.T) (bal : s.ctl.tree.balanced)
    (localTime : (Phys.edit w s e).work ≤ Width.span w.n) :
    Refines w (.edit s e) (Phys.edit w s e) := by
  let p := Eval.param w
  let v := Phys.staging p.value s.mem s.ctl e
  let z := Phys.publish p.value s v p
  have le : z.code.time ≤ (Phys.edit w s e).work := by
    simp only [Phys.edit,Phys.measure,z,v,p]
    omega
  have sim := refine_run (w:=w) (a:=.edit s e) (z:=z) (mid:=v.value.out) (drop:=retirement p.value s)
    (edit_ok w s e bal) (Nat.le_trans le localTime)
  have eq : (if retirement p.value s then Phys.host v.value.out else 0) =
      if s.age+1 < p.value.n then 0 else Phys.host v.value.out := by
    unfold retirement
    split <;> rfl
  rw [eq] at sim
  simpa only [Phys.edit,p,v,z,Action.old,Action.input,Action.prior,(Eval.param_ok w).eq] using! sim

theorem PhysBalanced {w : Params} {xs : Jobs τ} {r : Result (State τ)} {budget : Nat}
    {es : List (Edit τ.T)} (u : Phys.Current w xs r budget es) : r.state.ctl.tree.balanced := by
  obtain ⟨s,_,rep,_,inv⟩ := u.decode
  obtain ⟨_,_,_,_,act,_⟩ := inv.ledger
  rw [rep.ctl.tree]
  exact act.balanced

theorem first {w : Params} {xs : Jobs τ} {r : Result (State τ)} {budget : Nat}
    {es : List (Edit τ.T)} (u : Phys.Verified w xs r budget es) :
    Phys.Current w xs r budget es := by
  cases es
  · exact u
  · exact u.1

theorem fields {w : Params} {s : State τ} {es : List (Edit τ.T)} (u : Phys.AllWords w s es) :
    Words w.n s := by
  cases es
  · exact u
  · exact u.1

end Engine
end Interval.Live
