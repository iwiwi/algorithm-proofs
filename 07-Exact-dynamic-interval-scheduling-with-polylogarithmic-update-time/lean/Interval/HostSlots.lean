module

public import Interval.HostBorrow

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem sameLoad {x y : Load} (cell : x.live = y.live) (due : y.due ≤ x.due) :
    Accounting x y 0 0 := ⟨cell,due,Nat.zero_le _,Nat.zero_le _⟩

theorem single {x y : Load} (cell : x.live+1 = y.live) (due : y.due ≤ x.due) :
    Accounting x y 1 0 := ⟨cell,due,Nat.le_refl _,Nat.zero_le _⟩

theorem op_assign_ok (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) (ok : ready (τ:=τ) (.assign s v d k)) :
    Starts (τ:=τ) (.assign s v d k) := by
  apply openReq
  rw [dispatch]
  unfold op_assign
  change Shape d s at ok
  cases d with
  | zero =>
    cases ok
    · exact ⟨single rfl (Nat.le_refl _),True.intro⟩
    · exact ⟨unchanged _,True.intro⟩
  | succ d =>
    dsimp only
    split
    · refine ⟨?_,ok.branch.1,fun _ _ _ _ => True.intro⟩
      cases ok with
      | nil => exact single rfl (Nat.le_refl _)
      | @fork _ l r _ _ =>
        refine sameLoad ?_ (Nat.le_refl _)
        change 1+nodes l+nodes r = nodes l + (1+nodes r)
        omega
    · refine ⟨?_,ok.branch.2.1,fun _ _ _ _ => True.intro⟩
      cases ok with
      | nil => exact single rfl (Nat.le_refl _)
      | @fork _ l r _ _ =>
        refine sameLoad ?_ (Nat.le_refl _)
        change 1+nodes l+nodes r = nodes r + (1+nodes l)
        omega

theorem op_tabulate_ok (w : Params) (xs : Jobs τ) :
    Starts (τ:=τ) (.tabulate w xs) := by
  apply openReq
  rw [dispatch]
  unfold op_tabulate
  cases xs with
  | nil => exact ⟨unchanged noneDue,True.intro⟩
  | cons i xs =>
    exact ⟨unchanged noneDue,True.intro,fun _ _ _ r => tabulated w xs r⟩

theorem k_assignL_ok (s : Slots τ) (out : Payload τ .slots) :
    Returns (τ:=τ) (.assignL s) out := by
  apply resumeAt
  rw [resume]
  unfold k_assignL
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  change nodes out+(1+nodes s) = 1+nodes out+nodes s
  omega

theorem k_assignR_ok (s : Slots τ) (out : Payload τ .slots) :
    Returns (τ:=τ) (.assignR s) out := by
  apply resumeAt
  rw [resume]
  unfold k_assignR
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  change nodes out+(1+nodes s) = 1+nodes s+nodes out
  omega

theorem k_tabulate_ok (w : Params) (i : J τ) (out : Payload τ .slots) (ok : expects (τ:=τ) (.tabulate w i) out) :
    Returns (τ:=τ) (.tabulate w i) out := by
  apply resumeAt
  rw [resume]
  unfold k_tabulate
  exact ⟨unchanged _,ok⟩

end Host
end Engine
end Interval.Live
