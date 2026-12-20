module

public import Interval.HostWalk

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

open Storage (after entry Account)

variable {w : Params} {a : Action τ} {r : Result (State τ)} {v : Done τ}
  {c : Storage.Banks τ} {t h d : Nat}

def Prepared (w : Params) (a : Action τ) := ready (a.req w)

theorem prepared_start (w : Params) (xs : Jobs τ) : Prepared w (.start xs) := True.intro

theorem prepared_edit {xs : Jobs τ} {b : Nat} {es : List (Edit τ.T)}
    (cur : Current w xs a b es) (e : Edit τ.T) : Prepared w (.edit (run w a).state e) := by
  obtain ⟨s,_,rep,shape,inv⟩ := cur.decode
  obtain ⟨_,_,_,_,act,_⟩ := inv.ledger
  change (run w a).state.ctl.tree.balanced ∧ Shape (effective w).w (run w a).state.ctl.slots
  rw [rep.ctl.tree,rep.ctl.slots]
  exact ⟨act.balanced,shape⟩

/-- The driver and the compositional computation have exactly the same
result and both observations. In particular their terminal times coincide. -/
theorem fromPath (ok : Prepared w a) (p : Account w a r v c t h d) :
    Trip (program τ) (.go (a.req w)) v t h := by
  have run : ∃ u m g, Trip (program τ) (.go (a.req w)) u m g := by
    cases a with
    | start xs =>
      obtain ⟨m,g,trip,_,_⟩ := init_ok w xs
      exact ⟨_,_,_,trip⟩
    | edit s e =>
      obtain ⟨m,g,trip,_,_⟩ := edit_ok w s e ok.1
      exact ⟨_,_,_,trip⟩
  obtain ⟨u,m,g,trip⟩ := run
  have driver := trip.execute (Nat.le_max_left m t)
  have steps : Steps (program τ) (entry w a) (.halt v) t h := by
    have lift {b c : Storage.Banks τ} {x y : Config τ .finished} {n h f : Nat}
        (z : Storage.Pathway b x c y n h f) : Steps (program τ) x y n h := by
      induction z with
      | one i s => exact .one i s
      | append _ _ il ir => exact .append il ir
    exact lift p.path
  have eq := steps.drive (max m t-t) 0 0
  rw [Nat.add_sub_of_le (Nat.le_max_right ..),drive_halt,Nat.zero_add,Nat.zero_max] at eq
  change execute _ _ _ = _ at eq
  rw [driver] at eq
  obtain ⟨same,rfl,rfl⟩ := Reading.mk.inj eq
  rw [← Config.halt.inj same]
  exact trip

theorem record (ok : Prepared w a) (p : Account w a r v c t h d) :
    Each Counts (entry w a) (.halt v) t :=
  chain (fromPath ok p) ok .empty (deliver _)

theorem initial (w : Params) (a : Action τ) :
    (total (entry w a)).live = a.prior ∧ (total (entry w a)).due ≤ a.prior := by
  cases a with
  | start => exact ⟨rfl,Nat.le_refl _⟩
  | edit s e => exact ⟨rfl,Nat.le_add_right _ _⟩

theorem terminal (v : Done τ) :
    total (.halt v) = ⟨Phys.host v.state.ctl+retired v,0⟩ := rfl

theorem precise (ok : Prepared w a) (p : Account w a r v c t h d) :
    let x := entry w a
    a.prior+made x t = Phys.host r.state.ctl + retired v + cleared x t ∧
      made x t ≤ t ∧ cleared x t ≤ t ∧ cleared x t ≤ a.prior := by
  have z := record ok p
  obtain ⟨u,y,e,f⟩ := census z (Nat.le_refl _)
  obtain ⟨g,k⟩ := initial w a
  rw [g,z.endAt,terminal] at u
  rw [p.state]
  exact ⟨u,e,f,by omega⟩

theorem cap (ok : Prepared w a) (p : Account w a r v c t h d) {i : Nat} (le : i ≤ t) :
    a.prior + made (entry w a) i ≤
      a.prior + Phys.host v.middle + Phys.host v.state.ctl := by
  obtain ⟨u,_,_,f⟩ := precise ok p
  rw [p.state,retired] at u
  have := made_mono (entry w a) le
  split at u <;> omega

end Host
end Engine
end Interval.Live
