module
public import Reach.NumberedSelect

@[expose] public section

/-! The selected incidences are exact on either orientation. Determine the two candidate families from the traversal tables. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}

variable {f prev : V → V} {tag : V → E} {on : PredV V} {T : Options} {test : Rel Nat}
  {G : Items} {A : DF.State} {D : Tree Nat}

def assigned (on : PredV V) (tag : V → E) (e : E) := ∃ x, on x ∧ tag x = e

theorem Selections.hit (a : Selections d L v u test on T prev tag)
    (h : joins d e x y) : marked T (v x,v y,u e) = true ↔ assigned on tag e := by
  simp only [marked,Bool.or_eq_true,a.listed]
  constructor
  · exact fun t => t.elim (fun b => ⟨x,b⟩) (fun b => ⟨y,b⟩)
  rintro ⟨z,m,k⟩
  have b := (meet_edge (a.sound _ m).2.1).1
  rw [k] at b
  rcases either h b with g|g
  · exact .inl (g ▸ (show on z ∧ tag z = e from ⟨m,k⟩))
  exact .inr (g ▸ (show on z ∧ tag z = e from ⟨m,k⟩))

def parent (A : DF.State) (x y : Nat) :=
  decide (DF.par A x = y) && !(decide (x=y))

def prior (D : Tree Nat) (A : DF.State) (x y : Nat) :=
  isRoot A x && decide (Distance.level D y + 1 = Distance.level D x)

def outside (f : V → V) (x : V) := f x ≠ x
def over (f : V → V) (r x : V) := f x = x ∧ x ≠ r

theorem Rooted.want (t : Rooted v A f) (c : Image d L v u G) (g : DF.View A (erase G)) (x : V) :
    outside f x ↔ ∃ y, whole d L x y ∧ parent A (v x) (v y) = true := by
  simp only [parent,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro p
    obtain ⟨y,h,q⟩ := t.step c g x p
    exact ⟨y,h,q.2.1,Ne.symm q.2.2⟩
  rintro ⟨y,_,m,n⟩ a
  have k := (t.fixed c g x).mpr a
  exact n ((of_decide_eq_true k).symm.trans m)

theorem Rooted.ascend (t : Rooted v A f) {H : Items} {L' : List E} (c : Image d L' v u H)
    (g : DF.View A (erase H)) (l : Levels (whole d L) r (Distance.level D ∘ v)) (x : V) :
    over f r x ↔ ∃ y, whole d L x y ∧ prior D A (v x) (v y) = true := by
  simp only [prior,Bool.and_eq_true,decide_eq_true_eq,t.fixed c g]
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨y,u,k⟩ := l.prior x p
    exact ⟨y,u,h,k⟩
  rintro ⟨y,_,p,h⟩
  refine ⟨p,?_⟩
  rintro rfl
  have a : Distance.level D (v x) = 0 := l.root
  omega

end Reach.Cotree
