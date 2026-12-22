module
public import Reach.StrongQuotient

@[expose] public section

/-! Maximal proper strong sides partition any nonsingleton strong side of a block. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

structure Child (p : E → PredV V) (J : PredV E) (k : Nat) (A B : PredV E) : Prop where
  solid : strongSide p J k B
  below : B ⊏ A
  close : ∀ C, B ⊑ C → strongSide p J k C → C ⊏ A → C = B

theorem Child.inside (h : Child p J k A B) : B ⊑ A := h.below.le
theorem Child.member (h : Child p J k A B) : filled B := h.solid.1.inside
theorem Child.smaller [Listed E] (h : Child p J k A B) : size B < size A := h.below.lt

theorem Child.subordinate (a : Child p J k A B) (b : strongSide p J k C)
    (u : C ⊏ A) (v : filled (J ⊟ A)) (h : B e) (t : C e) : C ⊑ B := by
  rcases a.solid.nested b.1 a.inside u.le v with n|n|n
  · rw [a.close _ n b u]; exact sub.refl _
  · exact n
  exact (n _ h t).elim

theorem Child.same (a : Child p J k A B) (b : Child p J k A C)
    (v : filled (J ⊟ A)) (h : B e) (t : C e) : B = C :=
  b.close B (a.subordinate b.solid b.below v h t) a.solid a.below

theorem single_strong [Listed V] (t : bounded p J k) (m : J e) (u : filled (away J e)) :
    strongSide p J k (atom e) := by
  refine ⟨⟨⟨atom_sub m,⟨_,rfl⟩,u⟩,?_⟩,fun _ _ => atom_safe _ _ _⟩
  apply Nat.le_trans _ (t _ m)
  exact size_mono fun _ z => (congrFun (touch_atom p e) _ ▸ z.1)

variable [Listed E] [Listed V] (a : strongSide p J k A) (t : bounded p J k) (w : ¬solo A)
include a t w

theorem child_at (m : A e) : ∃ B, Child p J k A B ∧ B e := by
  have n : atom e ⊏ A := ⟨atom_sub m,fun u => w ⟨_,u.symm⟩⟩
  have f := (n.right a.1.le).more
  have h := single_strong t (a.1.le _ m) f
  let P := fun B => strongSide p J k B ∧ B ⊏ A
  obtain ⟨B,u,⟨l,i⟩,v⟩ := upper_exists (A:=atom e) (P:=P) ⟨h,n⟩
  exact ⟨B,⟨l,i,fun _ z j b => Classical.byContradiction fun q =>
    v _ ⟨z,Ne.symm q⟩ ⟨j,b⟩⟩,u _ rfl⟩

theorem children : Partition A (Child p J k A) :=
  ⟨fun _ h => h.inside,fun _ h => h.member,fun _ m => child_at a t w m,
    fun _ _ _ l u => l.same u a.1.outside⟩

end Reach.Sep
