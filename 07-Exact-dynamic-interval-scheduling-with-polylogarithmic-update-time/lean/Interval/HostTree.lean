module

public import Interval.HostSlots

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem op_insert_ok (x : Token τ) (t : Tree τ) :
    Starts (τ:=τ) (.insert x t) := by
  apply openReq
  rw [dispatch]
  unfold op_insert
  cases t with
  | empty => exact ⟨single rfl (Nat.le_refl _),True.intro⟩
  | node n y l r =>
    dsimp only
    repeat' split
    host_flat

theorem op_retire_ok (t : Tree τ) (path : Path) :
    Starts (τ:=τ) (.retire t path) := by
  apply openReq
  rw [dispatch]
  unfold op_retire
  cases t with
  | empty =>
    have eq : cut (.empty : Tree τ) path = 0 := by rw [cut]
    change Accounting ⟨cut (.empty : Tree τ) path,cut (.empty : Tree τ) path⟩ noneDue 0 0 ∧ True
    rw [eq]
    exact ⟨unchanged _,True.intro⟩
  | node n y l r =>
    match path with
    | [] =>
      have h : vertices (.node n y l r) = cut l [] + vertices r + 1 := by
        rw [all,vertices]; omega
      exact ⟨⟨h,Nat.le_of_eq h.symm,Nat.zero_le _,Nat.le_refl _⟩,
        True.intro,fun _ _ _ _ => True.intro⟩
    | true::p =>
      have h : 1+cut l p = cut l p+1 := Nat.add_comm ..
      exact ⟨⟨h,Nat.le_of_eq h.symm,Nat.zero_le _,Nat.le_refl _⟩,True.intro⟩
    | false::p =>
      have h : 1+cut r p = cut r p+1 := Nat.add_comm ..
      exact ⟨⟨h,Nat.le_of_eq h.symm,Nat.zero_le _,Nat.le_refl _⟩,True.intro⟩

theorem op_route_ok (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (ok : ready (τ:=τ) (.route w t s i)) :
    Starts (τ:=τ) (.route w t s i) := by
  apply openReq
  rw [dispatch]
  unfold op_route
  change t.balanced ∧ Shape w.w s at ok
  have h : (noneDue.add ⟨vertices t+nodes s,vertices t⟩) =
      ⟨vertices t+nodes s,vertices t⟩ := by simp [Load.add,noneDue]
  refine ⟨noChange _ _ h.symm,True.intro,?_⟩
  intro v n g r
  exact ⟨ok.2,compatible v t i ok.1 r⟩

theorem k_selectL_ok (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Returns (τ:=τ) (.selectL d x ys) out := by
  apply resumeAt
  rw [resume]
  unfold k_selectL
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro,fun _ _ _ _ => True.intro⟩
  exact (Nat.zero_add (vertices out)).symm

theorem k_selectR_ok (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Returns (τ:=τ) (.selectR x l) out := by
  apply resumeAt
  rw [resume]
  unfold k_selectR
  refine ⟨single ?_ (Nat.le_refl _),True.intro⟩
  change vertices out+vertices l+1 = vertices l+1+vertices out
  omega

theorem k_inserted_ok (out : Payload τ .tree) :
    Returns (τ:=τ) (.inserted) out := by
  apply resumeAt
  rw [resume]
  unfold k_inserted
  refine ⟨sameLoad ?_ (Nat.le_refl _),True.intro⟩
  exact (all out).symm

theorem k_insertL_ok (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Returns (τ:=τ) (.insertL y r) out := by
  apply resumeAt
  rw [resume]
  unfold k_insertL
  refine ⟨single ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.add_comm (cut out.1 out.2) 1

theorem k_insertR_ok (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Returns (τ:=τ) (.insertR y l) out := by
  apply resumeAt
  rw [resume]
  unfold k_insertR
  refine ⟨single ?_ (Nat.le_refl _),True.intro⟩
  exact Nat.add_comm (cut out.1 out.2) 1

theorem k_retire_ok (r : Tree τ) (out : Payload τ .number) :
    Returns (τ:=τ) (.retire r) out := by
  apply resumeAt
  rw [resume]
  unfold k_retire
  refine ⟨?_,True.intro⟩
  change Accounting ⟨0+vertices r,0+vertices r⟩ ⟨cut r [],cut r []⟩ 0 0
  rw [all,Nat.zero_add]
  exact unchanged _

end Host
end Engine
end Interval.Live
