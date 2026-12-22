module
public import Reach.Substars

@[expose] public section

/-! A tour of a face traverses all three edges of each old occurrence,
possibly in reverse order. A dual loop contributes twice. -/
namespace Reach.Thirds
open Flux Tape
variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}

theorem tour {a b : V} (h : Walk p a b L) :
    ∃ k, Walk (ends p) (.inl a) (.inl b) k ∧ k.Perm (rails L) := by
  induction h with
  | nil => exact ⟨[],.nil _,List.Perm.refl _⟩
  | @step a b c e l s _ ih =>
    obtain ⟨k,w,z⟩ := ih
    rcases s with eq|eq
    · refine ⟨segment e ++ k,?_,(List.Perm.refl (segment e)).append z⟩
      have u : site p (e,false) = a := by simp [site,eq]
      have v : site p (e,true) = b := by simp [site,eq]
      exact .step (.inl (by rw [ends,u])) (.step (.inl rfl) (.step (.inr (by rw [ends,v])) w))
    · refine ⟨(segment e).reverse ++ k,?_,(List.reverse_perm (segment e)).append z⟩
      have u : site p (e,true) = a := by simp [site,eq]
      have v : site p (e,false) = b := by simp [site,eq]
      exact .step (.inl (by rw [ends,u])) (.step (.inr rfl) (.step (.inr (by rw [ends,v])) w))

theorem twice (x y z : E) (l : List E) :
    (x::y::z::x::y::z::l).Perm (x::x::y::y::z::z::l) := by
  apply List.Perm.cons
  exact ((List.Perm.swap x z (y::z::l)).cons y).trans
    ((List.Perm.swap x y (z::y::z::l)).trans (((List.Perm.swap y z (z::l)).cons y).cons x))

variable [DecidableEq F]
theorem face_star (a : F) : (rails (star d a L)).Perm (star (side d) a (rails L)) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons e l ih =>
    change (rails (star d a (e::l))).Perm
      (star (side d) a (.inl (e,false):: .inr e :: .inl (e,true) :: rails l))
    by_cases u : (d e).1 = a
    · by_cases v : (d e).2 = a
      · simp only [star,side,site,twin,u,v,Bool.not_true,Bool.not_false,ite_true,
          Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
        exact ((List.Perm.refl (segment e ++ segment e)).append ih).trans (twice _ _ _ _)
      · simp [star,side,site,twin,u,v]
        exact (List.Perm.refl (segment e)).append ih
    · by_cases v : (d e).2 = a
      · simp [star,side,site,twin,u,v]
        exact (List.Perm.refl (segment e)).append ih
      · simpa [star,side,site,twin,u,v] using ih

theorem around_face (h : Rotation d p L) : Rotation (side d) (ends p) (rails L) := by
  intro a
  obtain ⟨v,l,w,q⟩ := h a
  obtain ⟨k,t,f⟩ := tour w
  exact ⟨_,_,t,f.trans ((q.flatMap_right segment).trans (face_star _))⟩

end Reach.Thirds
