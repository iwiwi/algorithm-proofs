module
public import Reach.NestedSites

@[expose] public section

/-! View a decomposition from a distinguished real edge. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def solo (A : PredV E) := ∃ e, A = atom e
def properCut (J A : PredV E) := ¬solo A ∧ ¬solo (J ⊟ A)
def irreducible (p : E → PredV V) (J : PredV E) (k : Nat) :=
  ∀ A, strongSide p J k A → ¬properCut J A
def complex (p : E → PredV V) (J : PredV E) (k : Nat) :=
  ∃ A, Tight p J k A ∧ properCut J A
def away (J : PredV E) (e : E) := J ⊟ atom e

theorem solo.le (a : solo A) (b : B ⊑ A) (t : filled B) : A ⊑ B := by
  obtain ⟨e,rfl⟩ := a
  obtain ⟨f,z⟩ := t
  have q : f = e := b _ z
  exact atom_sub (q ▸ z)

theorem properCut.rev (h : properCut J A) (a : A ⊑ J) : properCut J (J ⊟ A) :=
  ⟨h.2,by rw [back a]; exact h.1⟩

theorem root_cover (a : A ⊑ J) {e : E} (m : ¬A e) : A ⊑ away J e := by
  intro f h
  exact ⟨a _ h,fun t => m ((show f=e from t) ▸ h)⟩

theorem far_root {e : E} (m : J e) : filled (J ⊟ away J e) :=
  ⟨e,m,fun t => t.2 rfl⟩

theorem orient_cross (a : A ⊑ away J e) (b : Tight p J k B) (q : Cross J A B) :
    ∃ C, Tight p J k C ∧ Cross J A C ∧ C ⊑ away J e := by
  by_cases t : B e
  · exact ⟨_,b.rev,q.flip (a.trans (drop _ _)) b.le,root_cover b.rev.le (fun v => v.2 t)⟩
  exact ⟨_,b,q,root_cover b.le t⟩

theorem away_strict (u : A ⊑ away J e) (m : J e) (t : properCut J A) : A ⊏ away J e := by
  refine ⟨u,fun q => t.2 ⟨e,?_⟩⟩
  rw [q,away,back (atom_sub m)]

theorem anchored (t : complex p J k) (m : J e) :
    ∃ A, Tight p J k A ∧ ¬solo A ∧ A ⊏ away J e := by
  obtain ⟨A,h,w⟩ := t
  by_cases a : A e
  · exact ⟨_,h.rev,w.2,away_strict (root_cover h.rev.le fun t => t.2 a) m (w.rev h.le)⟩
  exact ⟨_,h,w.1,away_strict (root_cover h.le a) m w⟩

structure Maximal (p : E → PredV V) (J : PredV E) (k : Nat) (e : E) (A : PredV E) : Prop where
  cut : Tight p J k A
  large : ¬solo A
  lt : A ⊏ away J e
  top : ∀ B, A ⊑ B → Tight p J k B → B ⊏ away J e → B = A

theorem extend_side [Listed E] (h : Tight p J k A) (n : ¬solo A) (l : A ⊏ away J e) :
    ∃ B, A ⊑ B ∧ Maximal p J k e B := by
  let P := fun D => Tight p J k D ∧ D ⊏ away J e
  obtain ⟨B,u,⟨v,w⟩,t⟩ := upper_exists (P:=P) (A:=A) ⟨h,l⟩
  refine ⟨B,u,v,?_,w,?_⟩
  · intro b; exact n ((u.anti (b.le u h.inside)).symm ▸ b)
  intro C m q f
  exact Classical.byContradiction (fun a => t _ ⟨m,Ne.symm a⟩ ⟨q,f⟩)

theorem Maximal.proper (a : Maximal p J k e A) (m : J e) : properCut J A := by
  refine ⟨a.large,?_⟩
  intro s
  have f : (J ⊟ A) e := ⟨m,fun q => (a.lt.le e q).2 rfl⟩
  have g := s.le (atom_sub f) ⟨e,rfl⟩
  exact a.lt.ne (a.lt.le.anti (fun _ h => Classical.byContradiction fun n =>
    h.2 (g _ ⟨h.1,n⟩)))

end Reach.Sep
