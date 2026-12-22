module
public import Reach.ForkRules

@[expose] public section

/-! Join the three sparse relations. Source seeds for the solver are read directly from branch records. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}

noncomputable section

def equal (R : List Row) (L : List Leaf) : Hub.Wiring :=
  Hub.plus (Hub.block forceIndex focus node R L) (Hub.block tieIndex hub node R L)

def opposite (R : List Row) := Hub.block conflictIndex focus focus R R

def starts (R : List Row) := R.map focus ++ R.map hub

def resolve (R : List Row) (L : List Leaf) :=
  Hub.run (equal R L) (opposite R) (starts R)

theorem equal_link (R : List Row) (L : List Leaf) :
    Hub.link (equal R L) x y ↔
      (∃ a ∈ R, ∃ e ∈ L, focus a = x ∧ node e = y ∧ force a e) ∨
       ∃ a ∈ R, ∃ e ∈ L, hub a = x ∧ node e = y ∧ tie a e := by
  rw [equal,Hub.link_plus,Hub.link_block,Hub.link_block]

theorem opposite_link (R : List Row) :
    Hub.link (opposite R) x y ↔
      ∃ a ∈ R, ∃ b ∈ R, focus a = x ∧ focus b = y ∧ conflict a b := Hub.link_block ..

theorem solve_correct {R : List Row} {L : List Leaf}
    (h : ∃ s, Hub.Sat (equal R L) (opposite R) s) :
    Hub.Sat (equal R L) (opposite R) (Hub.sign (resolve R L)) := by
  apply Hub.correct h
  · intro x y v
    rcases (equal_link ..).mp v with ⟨a,k,e,_,rfl,_⟩|⟨a,k,e,_,rfl,_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem k)
    exact List.mem_append_right _ (List.mem_map_of_mem k)
  intro x y v
  obtain ⟨a,k,b,_,rfl,_⟩ := (opposite_link ..).mp v
  exact List.mem_append_left _ (List.mem_map_of_mem k)

namespace Layout
variable (D : Layout F)

theorem equal_iff : Hub.link (equal (rows D.bs D.es) D.es) x y ↔
    (∃ a e, focus (D.row a) = x ∧ node (D.leaf e) = y ∧
      ∃ b, F.rivals a b ∧ Dominates F.height (F.ret a) (F.ret b) e) ∨
    ∃ a e, hub (D.row a) = x ∧ node (D.leaf e) = y ∧ F.ret a e ∧
      Low F.height (F.arms (F.owner a)) e := by
  rw [equal_link]
  simp only [D.rows_iff,D.leaves]
  constructor
  · rintro (⟨_,⟨a,rfl⟩,_,⟨e,rfl⟩,q,r,v⟩|⟨_,⟨a,rfl⟩,_,⟨e,rfl⟩,q,r,v⟩)
    · exact .inl ⟨_,_,q,r,(D.force_iff ..).mp v⟩
    exact .inr ⟨_,_,q,r,(D.tie_iff ..).mp v⟩
  rintro (⟨a,e,q,r,v⟩|⟨a,e,q,r,v⟩)
  · exact .inl ⟨_,⟨a,rfl⟩,_,⟨e,rfl⟩,q,r,(D.force_iff ..).mpr v⟩
  exact .inr ⟨_,⟨a,rfl⟩,_,⟨e,rfl⟩,q,r,(D.tie_iff ..).mpr v⟩

theorem opposite_iff : Hub.link (opposite (rows D.bs D.es)) x y ↔
    ∃ a b, focus (D.row a) = x ∧ focus (D.row b) = y ∧ F.rivals a b ∧
      (∃ e, Dominates F.height (F.ret a) (F.ret b) e) ∧
      ∃ f, Dominates F.height (F.ret b) (F.ret a) f := by
  rw [opposite_link]
  simp only [D.rows_iff]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,q,r,v⟩
    exact ⟨_,_,q,r,(D.conflict_iff ..).mp v⟩
  rintro ⟨a,b,q,r,v⟩
  exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,q,r,(D.conflict_iff ..).mpr v⟩

end Layout
end

end Reach.LR
