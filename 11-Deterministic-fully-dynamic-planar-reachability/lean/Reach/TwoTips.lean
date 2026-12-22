module
public import Reach.AnchorSide

@[expose] public section

/-! In a skeleton with no further strong splits, two maximal rooted sides cover all but the root. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem between (a : A ⊑ B) : C ⊟ B ⊑ C ⊟ A :=
  fun _ t => ⟨t.1,fun m => t.2 (a _ m)⟩

theorem side_big (h : Cross J A B) : ¬solo B := by
  rintro ⟨e,rfl⟩
  exact atom_safe _ _ _ h.sym

theorem beside (a : A ⊑ away J e) (b : B ⊑ away J e) (m : J e)
    (t : filled (A ⋒ B)) (u : ¬A ⊑ B) (v : ¬B ⊑ A) : Cross J A B := by
  apply Classical.byContradiction
  intro q
  rcases nested_of a b (far_root m) q with j|j|j
  · exact u j
  · exact v j
  obtain ⟨f,z⟩ := t
  exact j _ z.1 z.2

variable [Listed V] (r : joined p J k) (t : irreducible p J k) (m : J e)
    (a : Maximal p J k e A)

include r a in
theorem Maximal.cover (b : Tight p J k B) (u : B ⊑ away J e) (q : Cross J A B) :
    A ⋓ B = away J e := by
  apply Classical.byContradiction
  intro n
  have h := a.top _ (fun _ z => Or.inl z) (uncross r a.cut b q).2.1 ⟨a.lt.le.join u,n⟩
  obtain ⟨x,i,j⟩ := q.right
  exact j (h ▸ (show (A ⋓ B) x from .inr i))

omit [Listed V] in
include t m a in
theorem Maximal.partner [Listed E] : ∃ B, Maximal p J k e B ∧ Cross J A B := by
  obtain ⟨C,v,w⟩ : ∃ C, Tight p J k C ∧ Cross J A C := by
    apply Classical.byContradiction; intro n
    exact t A ⟨a.cut,fun _ h u => n ⟨_,h,u⟩⟩ (a.proper m)
  obtain ⟨D,h,q,u⟩ := orient_cross a.lt.le v w
  have f : D ≠ away J e := by
    intro eq
    obtain ⟨x,l,j⟩ := q.left
    exact j (eq.symm ▸ a.lt.le x l)
  obtain ⟨B,o,b⟩ := extend_side h (side_big q) ⟨u,f⟩
  refine ⟨B,b,beside a.lt.le b.lt.le m ?_ ?_ ?_⟩
  · exact q.base.imp (fun x l => ⟨l.1,o _ l.2⟩)
  · intro i
    have e := a.top B i b.cut b.lt
    obtain ⟨z,b,j⟩ := q.right
    exact j (e ▸ o _ b)
  intro i
  obtain ⟨z,v,n⟩ := q.right
  exact n (i _ (o _ v))

include r a m in
theorem Maximal.remains (v : Tight p J k (away J e ⊟ A)) :
    strongSide p J k (away J e ⊟ A) := by
  refine ⟨v,?_⟩
  intro B h q
  obtain ⟨C,i,w,l⟩ := orient_cross (drop _ _) h q
  obtain ⟨u,⟨_,d⟩,m₁⟩ := w.base
  obtain ⟨z,⟨g',j⟩,n⟩ := w.left
  obtain ⟨y,r₁,o⟩ := w.right
  have v : A y := Classical.byContradiction fun b => o ⟨l _ r₁,b⟩
  have p : C ⊏ away J e := ⟨l,fun t => n (t.symm ▸ g')⟩
  have h : ¬A ⊑ C := by
    intro a'
    have s := a.top C a' i p
    exact d (s ▸ m₁)
  have c := beside a.lt.le l m ⟨y,v,r₁⟩ h (fun d' => d (d' _ m₁))
  have b := Maximal.cover r a i l c
  have e' : (A ⋓ C) z := b.symm ▸ g'
  exact e'.elim j n

end Reach.Sep
