module
public import Reach.Reorder

@[expose] public section

/-! Count arbitrary wedge rearrangements with ordinary or
reversed wedges. The old and new dart types need not agree. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Naming Model
variable {n k i : Nat} {X Y Z : Graph n} {a : Atlas X} {b : Atlas Y} {D R : PredV Nat}
  {V E : Type} {g h : Group n V E} {G H A F : List (Group n V E)}
  {c d : Component n}
variable {g' h' : Group n (Place n) (Label n)}

theorem flip_cost (z : Replace a.groups b.groups g' h')
    (u : g'.c.ports → h'.c.ports) (turn : Signal g'.c.ports)
    (s : g'.c.ports → g'.c.ports) (W : List (Wedge g'.c.f.r s turn))
    (labels : ∀ x, g'.c.a x = h'.c.a (u x)) (onto : ∀ y, ∃ x, u x = y)
    (mate : ∀ x, u (twin x) = twin (u x))
    (flags : ∀ x, g'.c.M x = h'.c.M (u x))
    (pair : ∀ x, turn x = turn (twin x))
    (conjugate : ∀ x, h'.c.f.r (u x) = u (s x)) (cover : coversWedges g'.c.f.r s turn W) :
    deltaCost a b (2*W.length+1) := by
  let S := fun x => ¬intactAt g'.c.f.r s turn x
  have q : ShiftOrder g'.c h'.c u turn S (fun _ => False) := by
    refine ⟨labels,onto,mate,fun x _ => ⟨flags _,flags _⟩,pair,?_⟩
    intro x r
    obtain ⟨t,v⟩ := Classical.byContradiction r
    refine ⟨t,?_⟩
    unfold neighbors at v ⊢
    split at v <;> rename_i w
    · rw [ite_eq_left w,conjugate,v]
    rw [ite_eq_right w,conjugate,v]
  have cost : Budget (fun _ : Nat => False) 0 := ⟨[],Nat.le_refl _,fun _ v => v.elim⟩
  simpa using reorder z q (seam_budget cover) cost

theorem no_change (a : Atlas X) : deltaCost a a 0 := by
  have stays : stillPresent a.groups a.groups (fun _ => False) :=
    fun _ m x _ => ⟨_,m,x,rfl⟩
  have e : OrderedEdit a.groups a.groups (fun _ => False) :=
    ⟨fun _ m _ n => disjoint_change a.disjoint m n _,stays,stays⟩
  exact marked_enough e ⟨[],Nat.le_refl _,fun _ v => v.elim⟩
    (fun _ m n => (n m).elim)

end Reach.Pairs
