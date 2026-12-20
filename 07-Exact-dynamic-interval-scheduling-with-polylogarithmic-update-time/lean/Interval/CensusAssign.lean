module

public import Interval.CensusTries

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

variable {s t : Slots τ} {r : List (Role τ)}

theorem assignLeaf (s : Slots τ) (v : Option (J τ)) :
    Move ⟨[],[.own s]⟩ ⟨[],[.own (.item v)]⟩ (Host.hole s) := by
  refine fresh_slot (before:=cells s) (after:=[]) (v:=some (.item v)) ?_ ?_ ?_ ?_
  · cases s <;> simp [pool,keep,cells,Host.hole]
  · intro k h; cases h with
    | own _ x => exact .own _ x
  · simp [pool,keep]
  · exact List.Perm.refl _

theorem assignStart (s : Slots τ) (l r : Slots τ)
    (perm : (cells s.left ++ cells s.right).Perm (cells l ++ cells r)) :
    Move ⟨[],[.own s]⟩ ⟨[],[.own l,.parent r]⟩ (Host.hole s) := by
  let part := cells l ++ cells r
  have size := perm.length_eq
  have drop : ∃ z, (cells s).Perm (z ++ (cells s.left ++ cells s.right)) ∧
      z.length + Host.hole s = 1 := by
    cases s with
    | nil => exact ⟨[],List.Perm.refl _,rfl⟩
    | item i => exact ⟨[some (.item i)],List.Perm.refl _,rfl⟩
    | fork x y => exact ⟨[some (.fork x y)],List.Perm.refl _,rfl⟩
  obtain ⟨z,old,len⟩ := drop
  refine fresh_slot (before:=z) (after:=part) (v:=none) ?_ ?_ ?_ ?_
  · have eq := old.length_eq
    simp only [pool,List.flatMap_cons,List.flatMap_nil,keep,List.append_nil,
      List.length_cons,List.length_append] at *
    omega
  · intro k h; cases h with
    | own _ x => exact .own _ (.parent _ x)
  · simp only [pool,List.flatMap_cons,List.flatMap_nil,keep,List.append_nil]
    exact old.trans (perm.append_left _)
  · simp only [pool,List.flatMap_cons,List.flatMap_nil,keep,List.append_nil]
    exact List.perm_middle

theorem assignFinish (s t l r : Slots τ)
    (perm : (cells s ++ cells t).Perm (cells l ++ cells r)) :
    Move ⟨[],[.own s,.parent t]⟩ ⟨[],[.own (.fork l r)]⟩ 0 := by
  refine fresh_slot (before:=[none]) (after:=cells l++cells r) (v:=some (.fork l r)) ?_ ?_ ?_ ?_
  · have := perm.length_eq
    simp only [pool,List.flatMap_cons,List.flatMap_nil,keep,List.append_nil,
      cells,List.length_append,List.length_cons] at *
    omega
  · intro k h
    cases h with
    | own _ w =>
      cases w with
      | parent _ t => exact .own _ t
  · simp only [pool,List.flatMap_cons,List.flatMap_nil,keep,List.append_nil]
    exact List.perm_middle.trans (perm.cons _)
  · simp [pool,keep,cells]

theorem op_assign_move (s : Slots τ) (v : Option (J τ)) (d k : Nat) :
    Move (request (τ:=τ) (.assign s v d k)) (head (op_assign s v d k)) (Host.hole s) := by
  cases d with
  | zero => exact assignLeaf s v
  | succ d =>
    rw [op_assign]
    split
    · exact assignStart s _ _ (List.Perm.refl _)
    · exact assignStart s _ _ List.perm_append_comm

theorem op_lookup_move (s : Slots τ) (d k : Nat) :
    Move (request (τ:=τ) (.lookup s d k)) (head (op_lookup s d k)) 0 := by
  cases d with
  | zero => exact release [] s
  | succ d =>
    rw [op_lookup]; split
    · exact focus (left s)
    · exact focus (right s)

end Census
end Engine
end Interval.Live
