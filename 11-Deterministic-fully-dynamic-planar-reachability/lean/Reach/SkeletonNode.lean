module
public import Reach.HubPieces

@[expose] public section

/-! The canonical quotient at every internal node has the parallel, serial or rigid form. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable [Listed E] [Listed V] (a : strongSide p J k A) (t : bounded p J k) (w : ¬solo A)
    {L : PredV (PredV E)}
include a t w

theorem no_middle (h : strongSide (rim p J) (hub p J k A) k L)
    (u : properCut (hub p J k A) L) (o : ¬ L (J ⊟ A)) : False := by
  have q := hub_parts a t w
  have f := q.transfer h
  have g := branch_strict a t w h.1.le o u.2
  obtain ⟨e,m⟩ := f.1.inside
  obtain ⟨B,hb,b⟩ := m
  have l := hub_hit (h.1.le _ hb) b (g.le _ ⟨_,hb,b⟩)
  have eq := l.close _ (expand_of hb) f g
  apply u.1
  exact ⟨B,q.inj h.1.le (atom_sub (h.1.le _ hb)) (eq.trans (expand_atom _).symm)⟩

theorem reduced : irreducible (rim p J) (hub p J k A) k := by
  intro L h u
  by_cases e : L (J ⊟ A)
  · exact no_middle a t w h.rev (u.rev h.1.le) (fun m => m.2 e)
  exact no_middle a t w h u e

omit a t w in
theorem spqr_node (r : joined p J 2) (b : bounded p J 2) (z : strongSide p J 2 A)
    (h : ¬solo A) :
    let H := hub p J 2 A
    let d := rim p J
    StrongParts p J 2 H ∧ joined d H 2 ∧ realPairs d H ∧
    (parallel d H ∨ serial d H ∨ (Rigidity.Firm (span d H) ∧
      ∀ e f, H e → H f → d e = d f → e = f)) := by
  have q := hub_parts z b h
  have y := q.joined r
  have s := q.ceiling
  have d := reduced z b h
  have v : plenty (hub p J 2 A) := by
    intro B l
    have m := (q.closed _ l).1.outside
    obtain ⟨e,u,n⟩ := m
    obtain ⟨D,g,c⟩ := q.cover _ u
    exact ⟨D,g,fun t => n ((show D = B from t) ▸ c)⟩
  exact ⟨q,y,rank_pairs y s v,skeleton y s d⟩

end Reach.Sep
