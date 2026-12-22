module

public import RangeMode.SiftSeries

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Circuit

/-- The input and each successive filter have a geometric budget.
All survivor counts are actual counts on the input, independent of
the list representation. -/
structure Budget (p : Circuit) (x : Inputs) (B : Nat) : Prop where
  pos : 0 < B
  rounds : p.depth ≤ B
  space : ∀ i ≤ p.depth, (3*p.n i*(p.shape i).a + weight p.U (x.keep i))*2^(i/2) ≤
    192*B*(p.shape i).a
  last : weight p.U (x.keep p.depth) ≤ 57*B

theorem live_cost {p : Circuit} {m : Wires} {w : Stream} {x : Inputs} {B : Nat}
    (h : p.Ready m x) (hw : Fits (p.shape 0) (p.n 0) x.S w) (hb : p.Budget x B)
    {i : Nat} (hi : i ≤ p.depth) : p.liveWords m w i * 2^(i/2) ≤ 192*B := by
  have hh := size_bound (exec_ok h hw hi)
  rw [p.span _ hi] at hh
  apply Nat.le_of_mul_le_mul_right _ (p.shape i).ha
  rw [liveWords,Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh) (hb.space i hi)

theorem run_ok {p : Circuit} {m : Wires} {w : Stream} {x : Inputs} {B : Nat}
    (h : p.Ready m x) (hw : Fits (p.shape 0) (p.n 0) x.S w) (hb : p.Budget x B) (f : Vec) :
    let v := p.run m w f
    v.time ≤ 400000*B ∧
    (∀ i ≤ p.depth, p.liveWords m w i ≤ 192*B) ∧
    ∀ k < p.U, x.S k → (∀ i < p.depth, x.X i k = x.Y i k) → f k ≤ f v.val := by
  have hh {i : Nat} (hi : i ≤ p.depth) := live_cost h hw hb hi
  have hb' (i : Nat) (hi : i ≤ p.depth) : p.liveWords m w i ≤ 192*B :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (hh hi)
  have hs : total p.depth (p.liveWords m w) ≤ 4*(192*B) :=
    halves p.depth fun _ hi => hh (Nat.le_of_lt hi)
  have ht := p.exec_time m w (Nat.le_refl _)
  obtain ⟨ht',hx⟩ := winner_ok h.last (exec_ok h hw (Nat.le_refl _)) f
  rw [p.span _ (Nat.le_refl _)] at hx ht'
  refine ⟨?_,hb',fun k hk hs he => hx k hk (Inputs.retained hs p.depth he)⟩
  have h₁ := hb.pos; have h₂ := hb.rounds; have h₃ := hb.last
  have h₄ := hb' _ (Nat.le_refl _)
  unfold liveWords at *
  dsimp only [run,Work.charge]
  omega

end Circuit

end RangeMode.Sift
