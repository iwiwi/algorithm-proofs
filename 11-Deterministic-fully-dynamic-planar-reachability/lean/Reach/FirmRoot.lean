module
public import Reach.RootPiece

@[expose] public section

/-! Away from a pole pair every surviving cut lies in just one child of the new rigid root. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem Node.spans {L : PredV (PredV E)} (h : Node p J k L) (u : Tight p J k A)
    (n : ¬∃ B, L B ∧ A ⊑ B) (m : ¬∃ B, L B ∧ J ⊟ A ⊑ B) : Across L A := by
  let M := project L A
  have s₀ : M ⊑ L := fun _ t => t.1
  have eq : expand M = A := by
    refine sub.anti ?_ ?_
    · rintro e ⟨B,⟨_,g⟩,t⟩
      exact g _ t
    intro e t
    obtain ⟨B,l,v⟩ := h.cover _ (u.le _ t)
    rcases fitted (h.closed _ l) u with i|i|i|i
    · exact (n ⟨_,l,i⟩).elim
    · exact (m ⟨_,l,i⟩).elim
    · exact ((i _ t).2 v).elim
    exact ⟨_,⟨l,fun _ b => Classical.byContradiction fun z => (i _ ⟨h.le _ l _ b,z⟩).2 b⟩,v⟩
  exact across_of h.toStrongParts u (fun a => (h.sits _ a).elim n m) eq s₀

theorem Node.locate {L : PredV (PredV E)} (h : Node p J k L)
    (g : ¬complex (rim p J) L k) (u : Tight p J k A) :
    (∃ B, L B ∧ A ⊑ B) ∨ ∃ B, L B ∧ J ⊟ A ⊑ B := by
  apply Classical.or_iff_not_imp_left.mpr; intro n
  exact Classical.byContradiction fun m => g ((h.spans u n m).complex h u)

variable {K : PredV E} [Listed E] [Listed V]
variable (g : Added J K e) (r : joined p J 2) (s : joined p K 2) (t : bounded p K 2)
variable (j : filled J) (w : ¬solo J)

include g r s t j w
variable (n : ¬parallel (rim p K) (topNode p J K))
include n

theorem Added.whole_root :
    Rigidity.Firm (span (rim p K) (topNode p J K)) ∧
    ¬complex (rim p K) (topNode p J K) 2 := by
  have q := g.node t j w
  have cut := q.reduced t (g.prev.nonempty j)
  have v := g.not_serial r s t j w
  exact ⟨firm (q.joined s) q.ceiling cut n v,
    fun d => v (in_series (q.joined s) q.ceiling cut n d)⟩

theorem Added.envelope (l : A ⊏ J) (u : Tight p K 2 A) :
    ∃ B, Child p K 2 J B ∧ A ⊑ B := by
  have q := g.node t j w
  have z : ¬ A e := fun h => g.fresh (l.le _ h)
  rcases q.locate (g.whole_root r s t j w n).2 u with ⟨B,b,i⟩|⟨B,b,i⟩
  · obtain ⟨f,m⟩ := u.inside
    exact ⟨B,hub_hit b (i _ m) (l.le _ m),i⟩
  have h : B = atom e := q.unique _ _ _ b (g.marker p) (i _ ⟨g.here,z⟩) rfl
  obtain ⟨f,m,v⟩ := l.more
  have y := i _ ⟨g.prev _ m,v⟩
  rw [h] at y
  exact (g.fresh ((show f=e from y) ▸ m)).elim

theorem Added.no_pole_pair (l : A ⊏ J) (u : Tight p K 2 A) : rim p J A ≠ p e := by
  obtain ⟨B,b,h⟩ := g.envelope r s t j w n l u
  have q := g.node t j w
  intro eq
  have sub : p e ⊑ rim p K B := by
    intro x m
    have i : rim p J A x := eq.symm ▸ m
    exact ⟨touch_sub h _ i.1,e,⟨g.here,fun v => g.fresh (b.inside _ v)⟩,m⟩
  have f := atom_mass s t g.here (show filled (away K e) from g.drop.symm ▸ j)
  have e₁ := g.marker_rim s t j
  have e₂ : p e = rim p K B := sub.equal (by rw [f]; exact b.solid.1.low)
  have l₁ : topNode p J K B := .inr b
  have z := no_parallel (q.joined s) q.ceiling (q.reduced t (g.prev.nonempty j))
    n (g.marker p) l₁ (e₁.trans e₂)
  exact g.fresh (b.inside _ (z ▸ (show atom e e from rfl)))

end Reach.Sep
