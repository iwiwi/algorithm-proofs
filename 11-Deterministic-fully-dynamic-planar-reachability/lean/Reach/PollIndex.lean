module
public import Reach.PollBudget

@[expose] public section

/-! Uniform assembly and access to the two permanent arc dictionaries, port dictionary and temporary override table. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {G : I → Source} {n x y : I → Nat} {A : I → Arcs} {L : I → List Cmd}
  {u : I → Cmd} {e : I → DF.Call}

abbrev Index := Tree Bool × List Nat
abbrev Maps := Tree (List Nat) × Index × Index
def dictionary (g : Source) : Maps :=
  (group (Apex.augmented g),accumulate (stamp (Apex.augmented g)),accumulate (stamp g.raw))

theorem fast_address (v : Quick Γ e) : Quick Γ (fun i => DF.addr (e i)) := v.first.code v.second

theorem fast_key (v : Quick Γ e) : Quick Γ (fun i => key (e i)) :=
  (constant _ 2).code ((constant _ 0).code (fast_address v))

theorem make_index (q : Quick Γ A) :
    Makes Γ (fun i => accumulate (stamp (A i))) (fun i => (A i).length) := by
  apply (q.map (m:=fun _ => key) (fun _ _ _ _ _ v => fast_key v)).join
  intro J Δ π p v
  exact (Sweeps.make_marks v).relax (by intro; simp)

theorem make_dictionary : Makes cold dictionary coldCost := by
  have s := (make_index cold_raw).slow (Apex.linear 7 (fun g =>
    Nat.le_trans (DF.raw_length_le g) (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  apply Apex.make_augmented.join
  intro J Δ π p v
  have r := Soft.reindex p Apex.augment_cost
  exact (v.group.slow r).pair (((make_index v).slow r).pair (p.lift s))

theorem override_cost (q : Quick Γ L) :
    Makes Γ (fun i => accumulate (banned (L i))) (fun i => (L i).length) := by
  have k : Makes Γ (fun i => banned (L i)) (fun i => (L i).length) := by
    unfold banned
    apply q.chooseMap (p:=fun _ (u : Cmd) => decide (u.1 ≠ 3)) (m:=fun _ (u : Cmd) => key u.2)
    · intro J Δ π x p _ v
      apply (v.first.eqNat (constant _ 3)).neg.congr
      intro i; simp [ne_eq]
    intro J Δ π x p _ v
    exact fast_key v.second
  apply k.join
  intro J Δ π p v
  apply (Sweeps.make_marks v).relax
  intro j; rw [banned,List.length_map]; exact List.length_filter_le ..

theorem mask_access (q : Quick Γ (fun i => dictionary (G i)))
    (w : Quick Γ (fun i => accumulate (banned (L i)))) :
    Access Γ (fun i => mask (G i) (L i)) := by
  intro J Δ π x p v
  exact (Sweeps.fast_marks q.second.first _ _ _ p v).neg.orElse
    ((Sweeps.fast_marks q.second.second _ _ _ p v).both (Sweeps.fast_marks w _ _ _ p v).neg)

end
end Reach.Poll
