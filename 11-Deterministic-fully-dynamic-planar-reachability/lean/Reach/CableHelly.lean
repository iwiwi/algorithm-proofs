module
public import Reach.Cable

@[expose] public section

/-! A bramble meets a common vertex in a tree. The argument charges one distinct exit edge per failed vertex. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

def full (m : Cable E X) := wire m (fun _ => True)
def snip (m : Cable E X) (i : E) := wire m (fun e => e ≠ i)
def within (G : Rel V) (P : PredV V) := fun x y => P x ∧ P y ∧ G x y

structure TightTree [Listed E] [Listed X] (m : Cable E X) : Prop where
  reach : connected (full m)
  few : pop E < pop X

def exit (m : Cable E X) (x z : X) (i : E) :=
  ∃ y, joins m i x y ∧ x ≠ y ∧ Path (snip m i) y z

variable {m : Cable E X} {e : E} {P : PredV X}

theorem joins.away (s : joins m e x y) (j : joins m e z t) (n : x ≠ z) : t = x :=
  (s.meet j n).2.symm

theorem exit_exists (p : Path (full m) x y) (n : x ≠ y) : ∃ e, exit m x y e := by
  induction p with
  | nil => exact (n rfl).elim
  | @step u v _ j ih =>
    obtain ⟨i,_,k⟩ := j
    by_cases a : x = u
    · subst u; exact ⟨i,_,k,n,.nil⟩
    obtain ⟨e,y,s,q,g⟩ := ih a
    have t : i ≠ e := by
      rintro rfl
      exact n (s.away k a).symm
    exact ⟨e,y,s,q,g.step ⟨i,t,k⟩⟩

theorem exit.extend (f : exit m x y e) (p : Path (within (full m) P) y z) (n : ¬P x) :
    exit m x z e := by
  obtain ⟨t,s,g,q⟩ := f
  refine ⟨_,s,g,q.trans (p.expand ?_)⟩
  rintro u v ⟨a,b,i,_,k⟩
  refine .edge ⟨i,?_,k⟩
  rintro rfl
  exact n ((s.away k (fun t => n (t ▸ a))).symm ▸ b)

variable [Listed E] [Listed X]

theorem TightTree.bridge (h : TightTree m) (k : joins m e x y) :
    ¬Path (snip m e) x y := by
  intro p
  have r : connected (snip m e) := by
    intro a b
    apply (h.reach a b).expand
    rintro u v ⟨i,_,j⟩
    by_cases n : i = e
    · subst i
      rcases k with k|k <;> rcases j with j|j <;> rw [k] at j <;>
        cases j <;> first | exact p | exact back (fun _ _ h => wire.swap h) p
    exact .edge ⟨i,n,j⟩
  have t := tree_size r x
  have w : size (fun i => i ≠ e) < size (fun _ => True) :=
    size_lt (fun _ _ => trivial) ⟨e,trivial,fun q => q rfl⟩
  rw [size_all] at w
  exact absurd (h.few) (Nat.not_lt.mpr (Nat.le_trans t w))

theorem TightTree.common (h : TightTree m) (k : exit m x z e) (j : exit m y z e) :
    x = y := by
  by_cases n : x = y
  · exact n
  obtain ⟨a,s,_,p⟩ := k
  obtain ⟨b,t,_,q⟩ := j
  obtain ⟨rfl,rfl⟩ := s.meet t n
  exact False.elim (h.bridge s (q.trans (back (fun _ _ h => wire.swap h) p)))

theorem TightTree.helly (h : TightTree m) (B : X → PredV X)
    (touch : ∀ x y, ∃ z, B x z ∧ B y z)
    (walk : ∀ x u v, B x u → B x v → Path (within (full m) (B x)) u v) :
    ∃ x, B x x := by
  apply Classical.byContradiction
  intro f
  have n (x) : ¬B x x := fun b => f ⟨x,b⟩
  have t : size (fun _ : X => True) ≤ size (fun _ : E => True) := by
    apply charge_once (fun e x => ∃ y, B x y ∧ exit m x y e)
    · intro x _
      obtain ⟨y,k,_⟩ := touch x x
      obtain ⟨e,j⟩ := exit_exists (h.reach x y) (fun a => n x (a ▸ k))
      exact ⟨e,trivial,y,k,j⟩
    rintro i _ x y _ _ ⟨u,a,k⟩ ⟨v,b,j⟩
    obtain ⟨z,s,t⟩ := touch x y
    exact h.common (k.extend (walk x u z a s) (n x)) (j.extend (walk y v z b t) (n y))
  rw [size_all,size_all] at t
  exact (Nat.not_le.mpr h.few) t

end Reach.Paths
