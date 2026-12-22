module
public import Reach.PollScale

@[expose] public section

/-! Rounding uses the length of a binary key, integer division by eight, and a short sequence of doublings. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

theorem time_exponent (q : Quick Γ n) :
    Quick Γ (fun i => exponent (n i)) ∧ TinyCost Γ (fun i => exponent (n i)) := by
  have s := short_digits q.bound
  have l := Few.length ⟨q.digits,s⟩
  exact ⟨(l.div (constant _ 8)).succ,
    (TinyCost.sum s (tinyConst _ 1)).ofLe (fun i => Nat.succ_le_succ (Nat.div_le_self ..))⟩

theorem quick_eighth (q : Quick Γ n) : Quick Γ (fun i => eighth (n i)) := by
  obtain ⟨l,t⟩ := time_exponent q
  apply rounds (val:=fun _ k => 2^k) l t _ (constant _ 1)
  · intro J Δ π k _ _ _ v
    exact ((v.mul (constant _ 2)).congr (fun i => (Nat.pow_succ ..).symm)).cost _
  have u := (constant Γ 256).mul q.succ.succ
  obtain ⟨c,d⟩ := u.bound.natOut
  refine ⟨c,fun i => ?_⟩
  apply Nat.lt_of_le_of_lt _ (d i.val.1)
  have w : 2^i.val.2 ≤ eighth (n i.val.1) := Nat.pow_le_pow_right (by decide) i.property
  exact Nat.le_trans w (Nat.le_trans
    (Nat.le_self_pow (by decide : (8:Nat) ≠ 0) _) (eighth_bounds _).2)

theorem quick_period (q : Quick Γ n) : Quick Γ (fun i => period (n i)) := by
  have v := quick_eighth q
  exact ((v.mul v).mul v).congr (by intro; simp [period,Nat.pow_succ])

theorem quick_work (q : Quick Γ n) : Quick Γ (fun i => work (n i)) := by
  have v := quick_eighth q
  exact (((quick_period q).mul v).mul v).congr (by intro; simp [work,period,Nat.pow_succ])

theorem quick_height (q : Quick Γ n) : Quick Γ (fun i => height (n i)) :=
  Bracket.quick_depth ((constant _ 48).mul q.succ.succ)

theorem tiny_height (q : Quick Γ n) : TinyCost Γ (fun i => height (n i)) :=
  Bracket.tiny_depth ((constant _ 48).mul q.succ.succ).bound

end
end Reach.Poll
