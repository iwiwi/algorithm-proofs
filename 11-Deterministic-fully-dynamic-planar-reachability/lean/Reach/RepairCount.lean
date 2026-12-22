module
public import Reach.Repair

@[expose] public section

/-! Charge cache misses to the lowest absent subtrees. Their
ancestors are counted by height. Dirty vertex charges split by
disjointness of sibling clusters. -/
namespace Reach.Tape
open Flux Ribbons Contours
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {B W : Nat} {bank : Cache} {D : PredV Nat} {l : Layout} {marks : List Nat}

open Classical in
noncomputable def absent (bank : Cache) (l : Layout) := if cached bank l then 0 else 1

noncomputable def changes (bank : Cache) : Layout → Nat
  | .leaf a => absent bank (.leaf a)
  | .fork a k => max (absent bank (.fork a k))
      (changes bank (k false) + changes bank (k true))

def dirt (marks : List Nat) (l : Layout) := (marks.filter l.area).length

theorem one_miss (m : ¬intact bank D l) (all : ∀ x, D x → x ∈ marks) :
    1 ≤ absent bank l + dirt marks l := by
  classical
  by_cases h : cached bank l
  · have t : ¬freeOf l.area D := fun q => m ⟨q,h⟩
    obtain ⟨x,u⟩ := Classical.not_forall.mp t
    obtain ⟨q,e⟩ := Classical.not_imp.mp u
    have a := all _ (Classical.byContradiction e)
    have l' : 0 < dirt marks l :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨a,q⟩)
    omega
  rw [absent,ite_eq_right h]; omega

theorem dirty_sum (j : Union R C) (marks : List Nat) :
    (marks.filter (C false).area).length + (marks.filter (C true).area).length =
    (marks.filter R.area).length := by
  induction marks with
  | nil => rfl
  | cons v m ih =>
    have s := vertex_add j v
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases a : (C false).area v <;> cases b : (C true).area v <;> cases c : R.area v <;>
      simp [a,b,c] at s ⊢ <;> omega

theorem combine_bills {h k f g x y a : Nat} (r : f ≤ (h+1)*x) (s : g ≤ (k+1)*y)
    (add : x+y ≤ a) (pos : 1 ≤ a) : f+g+1 ≤ (max h k+1+1)*a := by
  have r' := Nat.le_trans r (Nat.mul_le_mul_right x
    (show h+1 ≤ max h k + 1 by omega))
  have s' := Nat.le_trans s (Nat.mul_le_mul_right y
    (show k+1 ≤ max h k + 1 by omega))
  have z := Nat.add_le_add r' s'
  rw [← Nat.mul_add] at z
  have := Nat.le_trans z (Nat.mul_le_mul_left _ add)
  rw [Nat.succ_mul]
  omega

variable [DecidableEq E]
theorem Guide.events (g : Guide B W R l) (bank : Cache) (all : ∀ x, D x → x ∈ marks) :
    fee bank D l ≤ (l.height+1)*(changes bank l + dirt marks l) := by
  classical
  induction g with
  | @leaf R _ _ _ _ =>
    rw [fee,Layout.height,changes,Nat.zero_add,Nat.one_mul]
    split
    · exact Nat.zero_le _
    · exact one_miss (by assumption) all
  | @fork R C t _ _ z children ih =>
    rw [fee]
    split
    · exact Nat.zero_le _
    · rename_i m
      have p := one_miss m all
      have eq : dirt marks (t false)+dirt marks (t true) =
          dirt marks (.fork R.area t) := by
        rw [dirt,dirt,(children false).root,(children true).root]
        exact dirty_sum z _
      rw [changes,Layout.height]
      exact combine_bills (ih false) (ih true) (by omega) (by omega)

theorem Guide.fee (g : Guide B W R l) (bank : Cache) {k : Nat} (limit : Budget D k) :
    Tape.fee bank D l ≤ (l.height+1)*(changes bank l + k) := by
  obtain ⟨v,m,h⟩ := limit
  exact Nat.le_trans (g.events bank h) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.le_trans (List.length_filter_le _ _) m) _))

end Reach.Tape
