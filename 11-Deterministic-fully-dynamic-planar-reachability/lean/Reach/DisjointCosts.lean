module
public import Reach.Retrench

@[expose] public section

/-! The two restricted lists together have at most the original
number of arcs, with multiplicities and arbitrary private labels. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}
variable {P Q : Row} {r s : List Nat}

theorem no_cross (g : Agrees H pos v l)
    (t : Split (FamilyOn H pos v) v.length k a b P Q)
    (e : r = pick v (via v P Q (Inside a b)))
    (f : s = pick v (via v P Q (Outside a b))) (x : Nat) :
    keep l pos s x = true → keep l pos r x = true → False := by
  rw [kept_iff,kept_iff,e,f]
  rintro ⟨u,_,⟨i,p,rfl⟩,_,m,_⟩ ⟨_,z,_,⟨j,q,rfl⟩,_,o⟩
  obtain ⟨h,c,d,rfl,ip,iq,io⟩ := (picked _ _).mp p
  obtain ⟨l',w,n',rfl,jp,jq,ji⟩ := (picked _ _).mp q
  have u := (g _ _ h l').mp (m.trans o)
  exact t.separate ⟨c,d⟩ c w d n' io ji ⟨⟨d,.nil⟩,ip,iq⟩ ⟨⟨n',u⟩,jp,jq⟩

theorem two_sides {A : Type} (L : List A) (f g : A → Bool)
    (d : ∀ x, f x = true → g x = true → False) :
    (L.filter f).length + (L.filter g).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have := d x
    cases a : f x <;> cases b : g x <;> simp [List.filter,a,b] at * <;> omega

theorem split_size (q : Ordered n v) (g : Agrees H pos v l)
    (t : Split (FamilyOn H pos v) v.length (v.length/4) a b P Q)
    (e : r = pick v (via v P Q (Inside a b)))
    (f : s = pick v (via v P Q (Outside a b))) :
    r.length ≤ v.length-v.length/4 ∧ s.length ≤ v.length-v.length/4 ∧
    r.length + s.length ≤ v.length ∧
    (restrictTo l pos r).length+(restrictTo l pos s).length ≤ l.length := by
  have occ := no_cross g t e f
  have x := t.lower
  have y := t.upper
  have u := t.within
  have m : r.length ≤ b-a := e.symm ▸ inside_size q
  have z : s.length ≤ a+(v.length-b) := f.symm ▸ outside_size q
  refine ⟨by omega,by omega,by omega,?_⟩
  exact two_sides _ _ _ (fun _ h i => occ _ (Bool.and_eq_true _ _ |>.mp i).1
    (Bool.and_eq_true _ _ |>.mp h).1)

end Reach.Brush
