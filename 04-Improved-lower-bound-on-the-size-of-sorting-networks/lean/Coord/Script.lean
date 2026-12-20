module

public import Coord.Scheme

/-! # Dispatch outside same-polarity pairs -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

namespace Script
open Supply Moves

variable {R : Nat}

theorem FF (v : Fin R) : Script v .free .free := by
  refine ⟨.pair false,.null,.null,.null,none,⟨.inl ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,
    by change 24+0+0+0+1 ≤ 16+16; decide,?_,fun f o => Moves.FF _ o _ _⟩
  intro i; simp [stub,incident]

theorem FZ (v : Fin R) : Script v .free .done := by
  refine ⟨.due true .A,.due false .A,.null,.null,none,?_,?_,?_,fun f o => Moves.FZ _ o _ _⟩
  · exact ⟨.inr ⟨.inr ⟨rfl,.inl trivial⟩,.inr ⟨rfl,.inl trivial⟩⟩,rfl,rfl⟩
  · simp [fuel,Tag.fuel]
  · intro i; simp [stub,Tag.stub,incident]

theorem PF (v : Fin R) : Script v (.pair false) .free := by
  refine ⟨.due true (.C v v),.done,.due false (.one .R v),.null,none,?_,?_,?_,?_⟩
  · exact ⟨.inr ⟨.inr ⟨rfl,.inr trivial⟩,.inl rfl⟩,.inr rfl,rfl⟩
  · simp [fuel,Tag.fuel]
  · intro i; simp [stub,Tag.stub,incident]; split <;> omega
  · intro f o; simp only [color,Tag.color,↓reduceIte]
    exact Moves.PF _ o _

theorem PP (v : Fin R) : Script v (.pair false) (.pair false) := by
  refine ⟨.due true (.C v v),.done,.due false (.one .H v),.due false (.one .H v),
    none,?_,?_,?_,?_⟩
  · exact ⟨.inr ⟨.inr ⟨rfl,.inl rfl⟩,.inl rfl⟩,.inr rfl,.inr rfl⟩
  · simp [fuel,Tag.fuel]
  · intro i; simp [stub,Tag.stub,incident]; split <;> omega
  · intro f o; simp only [color,Tag.color,↓reduceIte]; exact Moves.PP _ o _

theorem PZ (v : Fin R) : Script v (.pair false) .done := by
  refine ⟨.done,.done,.due false (.one .U v),.null,none,
    ⟨.inr ⟨.inl rfl,.inl rfl⟩,.inr rfl,rfl⟩,?_,?_,fun f o => Moves.PZ (stock v) o _⟩
  · simp [fuel,Tag.fuel]
  · intro i; simp [stub,Tag.stub,incident]; split <;> omega

theorem pairs (v : Fin R) : Script v (.pair false) (.pair true) := by
  refine ⟨.done,.done,.done,.done,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,.inl rfl,.inl rfl⟩,?_,?_,
    fun f o => opposite_pairs (stock v) o _⟩
  · simp [fuel]
  · intro i; simp [stub,incident]

theorem pos (j : Tag R) : 1 ≤ j.fuel ∧ j.fuel ≤ 6 := by
  cases j <;> simp [Tag.fuel]

theorem marked_or (j : Job R) : j.normal = true ∨ ∃ k, j = .marked k := by
  cases j <;> simp [Job.normal]

theorem highF (v : Fin R) (j : Tag R) : Script v (.due false j) .free := by
  refine ⟨.done,.done,.null,.null,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩,?_,?_,?_⟩
  · simp only [fuel]; omega
  · intro i; simp [stub,incident]
  · intro f o; simp only [color]
    rcases marked_or (j.color f) with hn|⟨k,hk⟩
    · exact high_free (stock v) (j.fair f _) hn o _
    · rw [hk]; exact marked_fresh _ o _ k

theorem highZ (v : Fin R) (j : Tag R) : Script v (.due false j) .done := by
  refine ⟨.done,.done,.null,.null,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩,?_,?_,?_⟩
  · simp only [fuel,Nat.add_zero]; exact (pos j).1
  · intro i; simp [stub,incident]
  · intro f o; simp only [color]
    rcases marked_or (j.color f) with hn|⟨k,hk⟩
    · exact high_pool (stock v) (j.fair f _) hn o _
    · rw [hk]; exact marked_pool _ o _ k

theorem highL (v : Fin R) (j : Tag R) : Script v (.due false j) (.pair false) := by
  refine ⟨.done,.done,.null,.done,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,.inl rfl⟩,?_,?_,?_⟩
  · simp only [fuel]; omega
  · intro i; simp [stub,incident]
  · intro f o; simp only [color]
    rcases marked_or (j.color f) with hn|⟨k,hk⟩
    · exact high_lower (stock v) (j.fair f _) hn o _
    · rw [hk]; exact marked_low _ o _ k

theorem opposite (v : Fin R) (j k : Tag R) : Script v (.due false j) (.due true k) := by
  refine ⟨.done,.done,.null,.null,none,⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩,?_,?_,?_⟩
  · have := pos j; simp only [fuel]; omega
  · intro i; simp [stub,incident]
  · intro f o; simp only [color]
    rcases marked_or (j.color f) with hn|⟨b,hb⟩
    · rcases marked_or (k.color f) with ht|⟨b,hb⟩
      · exact Moves.opposite (stock v) (j.fair f _) (k.fair f _) hn ht o _
      · rw [hb]
        intro ql qu qd qf hl hu hd hq
        simp only [need] at hl hu hd hq; subst ql qu qd qf
        have hm := stock v
        have hf := j.fair f v.val
        refine ⟨_,none,(hf.call hm o).high,trivial,?_⟩
        intro A B ha hB
        obtain ⟨I,rfl,hI⟩ := ha.high
        obtain ⟨J,rfl,hJ⟩ := hB.low; cases hJ
        refine Result.mk (solid _ _ _) (solid _ _ _) .null .null
          (Plays.abandon_due I (marked b) true) ?_
        intro τ ht
        have := fault_nn b τ; have := (store v).cost_nn ht; have := ht (base f v)
        have := hI.reserve hm hf ht
        simp only [gap,Plays.solid,Cell.reserve,sumListRat,mint,ib_zero,ε]; grind
    · rw [hb]; exact marked_due (stock v) (k.fair f _) _ o b true

theorem forward (v : Fin R) (a : Stamp) (i : Fin R) :
    Script v (.due false (.one a i)) (.pair true) := by
  refine ⟨.done,.due false (.C i v),.null,.due true (.one .H v),some (i,v),
    ⟨.inr ⟨.inl rfl,.inr ⟨rfl,.inl rfl⟩⟩,rfl,.inr rfl⟩,?_,?_,?_⟩
  · simp [fuel,Tag.fuel]
  · intro j; simp only [incident,stub,Tag.stub]; split <;> split <;> omega
  · intro f o; by_cases he : f i=f v
    · simp only [color,Tag.color,he,↓reduceIte,base,gap,bne_self_eq_false]
      exact Moves.forward _ o a _
    · simp only [color,Tag.color,he,gap,↓reduceIte,show (f i != f v) = true from bne_iff_ne.mpr he]
      exact cut_pair (stock v) (Supply.fair (f i) _) (Supply.fair (f v) _) o a

theorem highU (v : Fin R) (j : Tag R) : Script v (.due false j) (.pair true) := by
  cases j with
  | one a i => exact forward v a i
  | A =>
    refine ⟨.done,.due false .W,.null,.due true (.one .H v),none,
      ⟨.inr ⟨.inl rfl,.inr ⟨rfl,.inl rfl⟩⟩,rfl,.inr rfl⟩,?_,?_,?_⟩
    · simp [fuel,Tag.fuel]
    · intro j; simp [stub,Tag.stub,incident]; split <;> omega
    · exact fun f o => A_pair (stock v) (Supply.fair (f v) _) o
  | W | C _ _ | K _ _ _ _ =>
    all_goals
      refine ⟨.done,.done,.null,.due true (.one .H v),none,
        ⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,.inr rfl⟩,?_,?_,?_⟩
      · simp [fuel,Tag.fuel]
      · intro j; simp [stub,Tag.stub,incident]; split <;> omega
      · intro f o
        simp only [color,Tag.color]
        first
        | exact W_pair (stock v) (Supply.fair (f v) _) o
        | split
          · first
            | exact tall (j:=.C _) (stock v) (Supply.fair _ _) (Supply.fair (f v) _) o (.C _) rfl
            | exact tall (stock v) (j:=.K) trivial (Supply.fair (f v) _) o .K rfl
          · exact marked_high (stock v) (Supply.fair (f v) _) o _

end Script
end Coordinated
