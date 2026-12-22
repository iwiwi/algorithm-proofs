module
public import Reach.ParallelUnion

@[expose] public section

/-! At least three strong sides with a common boundary make a single parallel node. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)} {T : PredV V}

theorem parallel_weak [Listed V] (u : Side J A) (h : bounded p J k)
    (v : parallel p J) (a : properCut J A) : ¬strongSide p J k A := by
  intro s
  obtain ⟨e,m⟩ := u.inside
  obtain ⟨f,n,o⟩ := u.outside
  obtain ⟨i,t,l⟩ := (atom_sub m).diff (fun q => a.1 ⟨_,q.symm⟩)
  obtain ⟨j,⟨w,z⟩,r⟩ := (atom_sub (show (J ⊟ A) f from ⟨n,o⟩)).diff
    (fun q => a.2 ⟨_,q.symm⟩)
  have b : ¬two e f j := fun x => x.elim (fun b => z (b.symm ▸ m)) r
  have side : Side J (two e f) := ⟨two_sub (u.le _ m) n,⟨e,.inl rfl⟩,j,w,b⟩
  have g : rim p J (two e f) ⊑ p f := by
    rintro x ⟨⟨a,s,l⟩,_⟩
    exact (v _ _ (side.le _ s) n) ▸ l
  exact s.2 _ ⟨side,Nat.le_trans g.size (h _ n)⟩
    ⟨⟨e,m,.inl rfl⟩,⟨i,t,fun q => q.elim l (fun b => o (b ▸ t))⟩,
       ⟨f,.inr rfl,o⟩,⟨j,w,fun q => q.elim z b⟩⟩

theorem many_outside (q : Partition J L) (u : tri L) (m : L A) : ¬solo (J ⊟ A) := by
  obtain ⟨B,C,b,c,n,v,w⟩ := tri_at u A
  obtain ⟨e,h⟩ := q.each _ b
  obtain ⟨f,i⟩ := q.each _ c
  rintro ⟨g,l⟩
  have t : (J ⊟ A) e := ⟨q.le _ b _ h,separate_pair q b m e h v⟩
  have z : (J ⊟ A) f := ⟨q.le _ c _ i,separate_pair q c m f i w⟩
  rw [l] at t z
  exact n (q.unique _ _ _ b c h (Eq.trans z (Eq.symm t) ▸ i))

theorem parallel_node [Listed V] (q : StrongParts p J k L) (u : tri L)
    (v : parallel (rim p J) L) : Node p J k L := by
  refine ⟨q,?_,fun _ => many_outside q.toPartition u,?_⟩
  · intro A B a b w
    obtain ⟨C,D,c,l,n,m,o⟩ := tri_at u A
    have ex : ∃ R, L R ∧ R ≠ A ∧ R ≠ B := by
      by_cases t : C=B
      · exact ⟨D,l,o,fun e => n (t.trans e.symm)⟩
      exact ⟨C,c,m,t⟩
    obtain ⟨R,r,h,g⟩ := ex
    obtain ⟨y,t⟩ := q.each _ r
    have k : B y := w.symm ▸ (show (J ⊟ A) y from
      ⟨q.le _ r _ t,separate_pair q.toPartition r a y t h⟩)
    exact separate_pair q.toPartition r b y t g k
  intro A h
  apply Classical.byContradiction; intro n
  let M := project L A
  have z : M ⊑ L := fun _ l => l.1
  have l : expand M = A := by
    refine sub.anti ?_ ?_
    · rintro e ⟨B,⟨_,s⟩,h⟩; exact s _ h
    intro e t
    obtain ⟨B,b,i⟩ := q.cover _ (h.1.le _ t)
    rcases fitted (q.closed _ b) h.1 with l|l|l|l
    · exact (n (.inl ⟨_,b,l⟩)).elim
    · exact (n (.inr ⟨_,b,l⟩)).elim
    · exact ((l _ t).2 i).elim
    exact ⟨B,⟨b,fun _ y => Classical.byContradiction fun o => (l _ ⟨q.le _ b _ y,o⟩).2 y⟩,i⟩
  have s := q.reflect z (l.symm ▸ h.1.toSide)
  have d : strongSide (rim p J) L k M := by
    refine ⟨q.from_tight z (l.symm ▸ h.1),?_⟩
    intro N w i
    have g := h.2 _ (q.tight w)
    rw [←l] at g
    exact g (by
      refine ⟨?_,?_,?_,?_⟩
      · rw [←q.cap z w.le]; exact q.filled ((meet_l _ _).trans z) i.base
      · rw [←q.minus z w.le]; exact q.filled ((drop _ _).trans z) i.left
      · rw [←q.minus w.le z]; exact q.filled ((drop _ _).trans w.le) i.right
      rw [←expand_join,←q.descend (z.join w.le)]; exact q.filled (drop _ _) i.far)
  apply parallel_weak s q.ceiling v _ d
  constructor
  · rintro ⟨B,b⟩
    rw [b,expand_atom] at l
    exact n (.inl ⟨B,z B (b.symm ▸ (show atom B B from rfl)), l ▸ sub.refl _⟩)
  rintro ⟨B,b⟩
  have k : L B := (show (L ⊟ M) B from b.symm ▸ (show atom B B from rfl)).1
  have eq : B = J ⊟ A := by rw [←expand_atom B,←b,q.descend z,l]
  exact n (.inr ⟨B,k,fun _ i => eq.symm ▸ i⟩)

end Reach.Sep
