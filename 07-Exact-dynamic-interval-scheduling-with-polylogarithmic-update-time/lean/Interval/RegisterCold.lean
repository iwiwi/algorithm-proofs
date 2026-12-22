module

public import Interval.RegisterReach

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {w : Params} {b c : Banks τ} {x : Config τ .finished} {t h d j : Nat}
   {B : Nat} {v : Done τ}

theorem cold_at {g : Heap τ} (r : Pathway b x c (.halt v) t h d)
    {q : Req τ .operation} {k : Frame τ .operation .finished}
    (here : after x j = .live (.push q k) .empty)
    (read : ∀ f, Storage.reqOK f q → Sees f g ∧ f.live = [])
    (len : c.cold.length = g.length) : c.cold = g := by
  have lt := before r.endAt here
  obtain ⟨f,ok,p⟩ := throughout r (Nat.le_of_lt lt)
  rw [here] at ok
  obtain ⟨u,empty⟩ := read f ok.1.1
  rcases u with l|l
  · rw [empty] at l
    exact (l.trans List.nil_prefix).eq_of_length len.symm |>.symm
  · exact ((l.trans p.cold).eq_of_length len.symm).symm

set_option backward.isDefEq.respectTransparency false in
theorem cold_if {u : Operation τ} {s : State τ}
    (r : Pathway b x c (.halt v) t h d)
    (here : after x j = .live (k_settle w s.age s.seed s.delta (erase u)) .empty)
    (len : c.cold.length = (Phys.settle w s u).dropped) :
    c.cold = [] ∨ c.cold = u.mem := by
  simp only [k_settle,Phys.settle,erase] at here len
  split at here
  · rename_i early
    rw [ite_eq_left early] at len
    split at here
    · rename_i low
      rw [ite_eq_left low] at len
      exact .inl (List.eq_nil_of_length_eq_zero len)
    · rename_i high
      rw [ite_eq_right high] at len
      exact .inr (cold_at r here (fun _ ok => ok) len)
  · rename_i late
    rw [ite_eq_right late] at len
    exact .inr (cold_at r here (fun _ ok => ok) len)

theorem cold_start {xs : Jobs τ} (l : Device.Ledger w (.start xs) v c t h d) :
    c.cold = [] := by
  have len := l.released
  rw [retval l.path.endAt (init_ok w xs)] at len
  exact List.eq_nil_of_length_eq_zero len

theorem cold_edit {s : State τ} {e : Edit τ.T} (bal : s.ctl.tree.balanced)
    (l : Device.Ledger w (.edit s e) v c t h d) :
    c.cold = [] ∨ c.cold = (Phys.staging (effective w) s.mem s.ctl e).mem := by
  have len := l.released
  rw [retval l.path.endAt (edit_ok w s e bal),(param_ok w).eq] at len
  obtain ⟨j,here⟩ := stage_at w s e bal
  exact cold_if (s:=s) l.path here len

end Registers
end Engine
end Interval.Live
