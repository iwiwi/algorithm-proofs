module
public import Reach.AcceptLayout

@[expose] public section

/-! A first unconditional instantiation. Only the fallback to a fresh embedding permits a linear number of changed successors. No RAM search bound is inferred from classical choice. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

open Classical in
noncomputable def incidenceBudget (X Y : Graph n) (x y : Fin n) :=
  if _ : Gains X Y x y then 24*n+8 else 6

theorem serve_event (a : Layout X) (l : planar Y) (d : Event X Y x y) :
    ∃ b : Layout Y, ∃ k, k ≤ incidenceBudget X Y x y ∧ PlaneSteps a.atlas b.atlas k := by
  have t : 6 ≤ incidenceBudget X Y x y := by unfold incidenceBudget; split <;> omega
  cases d with
  | idle h => exact ⟨_,_,Nat.zero_le _,idle_step a h⟩
  | flag e p h => exact ⟨_,_,by omega,flag_step a e p h⟩
  | drop h =>
    obtain ⟨v,_,_,m⟩ := h.remove a
    exact ⟨v,6,t,m.removes⟩
  | add h => rw [incidenceBudget,dite_eq_left h]; exact h.accept a l

theorem serve_input (a : Layout X) (o : Op n) (l : planar (after X o)) :
    ∃ z : Layout (after X o) × Nat,
      PlaneSteps a.atlas z.1.atlas z.2 ∧ z.2 ≤ 24*n+8 := by
  obtain ⟨b,k,u,w⟩ := serve_event a l (event X o)
  refine ⟨(b,k),w,Nat.le_trans u ?_⟩
  unfold incidenceBudget; split <;> omega

structure StoredLayout (X : Graph n) : Type 1 where
  value : Layout X

noncomputable def provider (n : Nat) : Provider n (24*n+8) 0 where
  State := StoredLayout
  view := fun s => s.value.atlas
  pot := fun _ => 0
  first := fun p => ⟨Classical.choice (layout_exists p)⟩
  lead := fun _ => Nat.le_refl 0
  move := fun a _ o _ q =>
    let z := Classical.choose (serve_input a.value o q)
    (⟨z.1⟩,z.2)
  legal := by
    intro _ a p o _ l
    obtain ⟨t,k⟩ := Classical.choose_spec (serve_input a.value o l)
    exact ⟨t,by simpa using k⟩

theorem signed_from_input (pos : 0 < n) : ∃ f : Method n, (provider n).Signed f := by
  obtain ⟨f,t⟩ := Provider.signed_online pos
  exact ⟨f,t _ _ _⟩

end Reach.Rotation
