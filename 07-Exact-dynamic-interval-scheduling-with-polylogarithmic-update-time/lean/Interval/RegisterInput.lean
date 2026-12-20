module

public import Interval.RegisterCold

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

def keySmall (n : Nat) : Edit τ.T → Prop
  | .put i => i.key < n
  | .del k => k < n

/-- All conditions on the immediate input are discharged from the
interface and the preceding verified prefix. -/
def Ready (w : Params) : Action τ → Prop
  | .start xs => Valid w.n xs
  | .edit s e => Words w.n s ∧ s.ctl.tree.balanced ∧ keySmall (τ:=τ) w.n e ∧
    Phys.Clean (boundFor w.n) (Phys.staging (effective w) s.mem s.ctl e).mem

variable {w : Params} {a : Action τ} {xs : Jobs τ} {b : Nat}
   {c : Banks τ} {v : Done τ} {t h d : Nat} {es : List (Edit τ.T)}

theorem ready_edit {e : Edit τ.T} (cur : Device.Current w xs a b (e::es))
    (leg : Legal w.n xs e) : Ready w (.edit (Device.run w a).state e) := by
  obtain ⟨s,_,rep,_,inv⟩ := cur.decode
  obtain ⟨_,_,_,_,active,_⟩ := inv.ledger
  refine ⟨cur.words,?_,?_,?_⟩
  · rw [rep.ctl.tree]
    exact active.balanced
  · cases e with
    | put i => exact leg.1
    | del k =>
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp leg
      exact active.valid.2.2 i mem
  · exact (Phys.staging_ok (w:=effective w) rep.clean (effective_ok w).1 rep.ctl
      active inv.young leg).grow.clean

theorem final_banks (r : Ready w a) (cur : Device.Current w xs a b es)
    (l : Device.Ledger w a v c t h d) : Good (boundFor w.n) c := by
  constructor
  · rw [l.live,← l.state]
    exact cur.words.clean
  · cases a with
    | start xs => rw [cold_start l]; exact clean_empty _
    | edit s e =>
      rcases cold_edit r.2.1 l with a|a
      · rw [a]; exact clean_empty _
      · rw [a]; exact r.2.2.2

theorem all_banks (r : Ready w a) (cur : Device.Current w xs a b es)
    (l : Device.Ledger w a v c t h d) {i : Nat} (le : i ≤ t) :
    ∃ q, valid q (after (entry w a) i) ∧ Good (boundFor w.n) q ∧
      4096*q.count ≤ (Device.run w a).peak := by
  obtain ⟨q,ok,p⟩ := throughout l.path le
  refine ⟨q,ok,(final_banks r cur l).before p,?_⟩
  have := p.count
  rw [l.peak]
  omega

end Registers
end Engine
end Interval.Live
