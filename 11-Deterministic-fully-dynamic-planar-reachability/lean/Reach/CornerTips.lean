module
public import Reach.TwoTips

@[expose] public section

/-! After contraction the three outer corners are represented by single elements. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem diff_cover (q : A ⋓ B = C) : C ⊟ A = B ⊟ A := by
  rw [←q]; funext f; apply propext; unfold minus union; grind

variable [Listed V] (r : joined p J k) (t : irreducible p J k) (m : J e)
    (a : Maximal p J k e A) (b : Maximal p J k e B) (q : Cross J A B)

include r t m a b q in
theorem residual : solo (B ⊟ A) := by
  have z := Maximal.cover r a b.cut b.lt.le q
  have d := diff_cover z
  have h := Maximal.remains r m a (by rw [d]; exact (uncross_side r b.cut a.cut q.sym).1)
  rw [d] at h
  apply Classical.byContradiction; intro l
  apply t _ h
  refine ⟨l,?_⟩
  intro u
  have s : A ⊑ J ⊟ (B ⊟ A) := fun _ g => ⟨a.cut.le _ g,fun w => w.2 g⟩
  exact a.large ((s.anti (u.le s a.cut.inside)).symm ▸ u)

structure Tips (p : E → PredV V) (J : PredV E) (k : Nat) (e : E)
    (A B : PredV E) (f g : E) : Prop where
  fst : Tight p J k A
  snd : Tight p J k B
  q : Cross J A B
  all : A ⋓ B = away J e
  far : J ⊟ (A ⋓ B) = atom e
  left : A ⊟ B = atom f
  right : B ⊟ A = atom g

include r t m in
theorem tips [Listed E] (c : complex p J k) : ∃ A B f g, Tips p J k e A B f g := by
  obtain ⟨C,h,n,d⟩ := anchored c m
  obtain ⟨A,_,v⟩ := extend_side h n d
  obtain ⟨B,w,j⟩ := Maximal.partner t m v
  have z := Maximal.cover r v w.cut w.lt.le j
  obtain ⟨g,l⟩ := residual r t m v w j
  obtain ⟨f,u⟩ := residual r t m w v j.sym
  exact ⟨A,B,f,g,v.cut,w.cut,j,z,by rw [z,away,back (atom_sub m)],u,l⟩

variable {f g : E} (s : Tips p J k e A B f g)
omit [Listed V]
include s

theorem Tips.swap : Tips p J k e B A g f := by
  have u : B ⋓ A = A ⋓ B := funext fun _ => propext or_comm
  exact ⟨s.snd,s.fst,s.q.sym,u.trans s.all,by rw [u,s.far],s.right,s.left⟩

theorem Tips.beside : A f ∧ ¬B f := by
  change (A ⊟ B) f
  rw [s.left]; exact rfl

theorem Tips.out : J e ∧ ¬ (A e ∨ B e) := by
  change (J ⊟ (A ⋓ B)) e
  rw [s.far]; exact rfl

theorem Tips.diff : f ≠ e ∧ g ≠ e ∧ g ≠ f :=
  ⟨fun u => s.out.2 (.inl (u ▸ s.beside.1)),
   fun u => s.out.2 (.inr (u ▸ s.swap.beside.1)),
   fun u => s.beside.2 (u ▸ s.swap.beside.1)⟩

end Reach.Sep
