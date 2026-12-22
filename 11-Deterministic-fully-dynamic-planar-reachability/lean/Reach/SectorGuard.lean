module
public import Reach.Winners

@[expose] public section

/-! Obtain a balanced split from the four sector traversals.
The pivot identifiers drive the row production code. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}
variable {c : Nat} {r s : Option Hit}

def rowOf (r : Option Hit) := r.map Hit.source

def cut (r : Option Hit) (b : Nat) :=
  ((r.map Hit.left).getD b)

abbrev W (H pos v a b c d r) :=
  Winner (FamilyOn H pos v) a b c d (List.range v.length) r

theorem record {w : Hit} (g : W H pos v a b c d (some w)) :
    ∃ i : Fin v.length, i.val = w.source ∧ a ≤ w.left ∧ w.left < b ∧
      c ≤ w.right ∧ w.right < d ∧ FamilyOn H pos v i w.left ∧ FamilyOn H pos v i w.right := by
  obtain ⟨_,⟨i,e,h,j,m⟩,q,t,u,y,z,l⟩ := g.sound _ rfl
  have step : q = i := Fin.ext (t.trans e.symm)
  subst q
  exact ⟨i,e,h,j,u,y,m,z,l⟩

theorem allowed_pair (i : Fin v.length) (p : a ≤ x) (q : x < b) (m : c ≤ y)
    (t : y < d) (l : FamilyOn H pos v i x) (u : FamilyOn H pos v i y) :
    allowed (FamilyOn H pos v) a b c d (List.range v.length) ⟨i,x,y⟩ :=
  ⟨List.mem_range.mpr i.isLt,⟨i,rfl,p,q,l⟩,i,rfl,m,t,u⟩

theorem get_guard (g : W H pos v a b b d r) (e : a ≤ b) :
    indexOk v.length (rowOf r) ∧
      Guard (FamilyOn H pos v) a b d (cut r b) (line H pos v (rowOf r)) := by
  cases r with
  | none =>
    refine ⟨by simp [indexOk,rowOf],e,Nat.le_refl _,.inl (fun _ v => v),?_,
      fun u => (Nat.lt_irrefl _ u).elim⟩
    intro i x y p q m t l u
    obtain ⟨_,j,_⟩ := g.low _ (allowed_pair i p q m t l u)
    contradiction
  | some w =>
    obtain ⟨i,s,p,q,m,t,l,u⟩ := record g
    have d : indexOk v.length (rowOf (some w)) := by
      simp [indexOk,rowOf,← s]
    refine ⟨d,p,Nat.le_of_lt q,as_pivot d,?_,?_⟩
    · intro j x y f h o r z a
      obtain ⟨_,b,e⟩ := g.low _ (allowed_pair j f h o r z a)
      obtain rfl := Option.some.inj b
      exact e
    intro _
    change ∃ z, _ ∧ _ ∧ line _ _ _ (some w.source) w.left ∧ line _ _ _ (some w.source) z
    rw [← s]
    exact ⟨w.right,m,t,l,u⟩

end Reach.Brush
