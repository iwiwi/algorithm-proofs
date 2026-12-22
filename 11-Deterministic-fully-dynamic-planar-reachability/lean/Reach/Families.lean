module
public import Reach.ReadyRigid

@[expose] public section

/-! Finite families, cut sides and their relative complements. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def sub (A B : PredV E) := ∀ e, A e → B e
def meet (A B : PredV E) : PredV E := fun e => A e ∧ B e
def union (A B : PredV E) : PredV E := fun e => A e ∨ B e
def minus (A B : PredV E) : PredV E := fun e => A e ∧ ¬B e
def filled (A : PredV E) := ∃ e, A e
def atom (e : E) : PredV E := fun a => a = e
def apart (A B : PredV E) := ∀ e, A e → B e → False

scoped infix:50 " ⊑ " => Reach.Sep.sub
scoped infixl:70 " ⋒ " => Reach.Sep.meet
scoped infixl:65 " ⋓ " => Reach.Sep.union
scoped infixl:70 " ⊟ " => Reach.Sep.minus

theorem sub.refl (A : PredV E) : A ⊑ A := fun _ h => h
theorem sub.trans (u : A ⊑ B) (v : B ⊑ C) : A ⊑ C := fun _ h => v _ (u _ h)
theorem sub.anti (u : A ⊑ B) (v : B ⊑ A) : A = B :=
  funext (fun e => propext ⟨u e,v e⟩)
theorem sub.nonempty (u : A ⊑ B) (v : filled A) : filled B := v.imp u
theorem sub.diff (t : A ⊑ B) (q : A ≠ B) : filled (B ⊟ A) := by
  apply Classical.byContradiction
  intro h
  exact q (t.anti fun e m => Classical.byContradiction fun n => h ⟨e,m,n⟩)

theorem meet_l (A B : PredV E) : A ⋒ B ⊑ A := fun _ h => h.1
theorem meet_r (A B : PredV E) : A ⋒ B ⊑ B := fun _ h => h.2
theorem drop (J A : PredV E) : J ⊟ A ⊑ J := fun _ h => h.1
theorem back (u : A ⊑ J) : J ⊟ (J ⊟ A) = A := by
  funext e; apply propext
  exact ⟨fun t => Classical.byContradiction fun n => t.2 ⟨t.1,n⟩,
    fun t => ⟨u _ t,fun s => s.2 t⟩⟩
theorem sub.join (u : A ⊑ J) (v : B ⊑ J) : A ⋓ B ⊑ J := fun e t => t.elim (u e) (v e)
theorem sub.cover (u : A ⊑ J) : A ⋓ J ⊟ A = J := by
  apply (u.join (drop _ _)).anti
  exact fun e t => (Classical.em (A e)).imp id (And.intro t)

theorem sub.size [Listed E] (u : A ⊑ B) : Wagner.size A ≤ Wagner.size B := size_mono u
theorem sub.smaller [Listed E] (u : A ⊑ B) (a : filled (B ⊟ A)) :
    Wagner.size A < Wagner.size B := size_lt u a
theorem sub.equal [Listed E] (u : A ⊑ B) (a : Wagner.size B ≤ Wagner.size A) : A = B :=
  Classical.byContradiction fun n => Nat.not_lt_of_ge a (u.smaller (u.diff n))

theorem minus_size [Listed E] (u : A ⊑ B) :
    size A + size (B ⊟ A) = size B := by
  have h : apart A (B ⊟ A) := fun _ a b => b.2 a
  exact (size_union h).symm.trans (congrArg size u.cover)

theorem inclusion [Listed E] (A B : PredV E) :
    size (A ⋒ B) + size (A ⋓ B) = size A + size B := by
  have a := minus_size (meet_l A B)
  have e : A ⊟ (A ⋒ B) = A ⊟ B := by funext i; apply propext; unfold minus meet; grind
  rw [e] at a
  have q : (A ⋓ B) ⊟ B = A ⊟ B := by funext i; apply propext; unfold minus union; grind
  have b := minus_size (A:=B) (B:=A ⋓ B) (fun _ v => Or.inr v)
  rw [q] at b; omega

end Reach.Sep
