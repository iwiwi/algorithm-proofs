module

public import Fast.CMarks

@[expose] public section
namespace Fast.Cascade
open Mat

open Letters

variable {l q c p : ℕ} {F I Y R W : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y] [Fintype R] [Fintype W] {T : Mat F R W}

def localCost (l p c : ℕ) := 64^l*(c+p+1)

def sandwich (s : Finset (Fin l)) (M : Cells F (Label l q) (Fields I Y l q)) :
    Cells F (Label l q) (Fields I Y l q) :=
  fun w v => sections F I Y s v ⊚ M w v ⊚ sections F I Y s v

def localizes (M : Cells F (Label l q) (Fields I Y l q)) :=
  ∀ w v i x, x ≠ v i → x ≠ w i →
    piece F I Y i x ⊚ M w v = M w v ⊚ piece F I Y i x

variable {M : Cells F (Label l q) (Fields I Y l q)}

theorem localizes.after (h : localizes M) (s : Finset (Fin l)) :
    localizes (sandwich s M) := by
  intro w v i x hv hw
  dsimp only [sandwich]
  rw [← mul_assoc',← mul_assoc',section_comm,
    mul_assoc' _ _ (M w v),h w v i x hv hw,
    ← mul_assoc' _ (M w v),mul_assoc',section_comm]
  simp only [mul_assoc']

theorem sandwich_more {s : Finset (Fin l)} {i : Fin l} (hi : i ∉ s) :
    sandwich (insert i s) M = fun w v =>
      piece F I Y i (v i) ⊚ sandwich s M w v ⊚ piece F I Y i (v i) := by
  funext w v
  dsimp only [sandwich]
  rw [section_step v hi]
  conv_lhs => rhs; rw [section_comm]
  simp only [mul_assoc']

theorem local_price (t c p : ℕ) :
    32 * (localCost t p c+p+1) ≤ localCost (t+1) p c := by
  have h : c+p+1 ≤ 64^t*(c+p+1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  unfold localCost
  rw [pow_succ,mul_right_comm _ 64]
  omega

/-- Conjugation by transforms selected separately for each source label. -/
theorem marked_cost (h2 : (2:F) ≠ 0) (hf : Large F q) (hm : Flexible T M c)
    (h : localizes M) (hp : ∀ a : Slots l q → F, Encoded T (wave I a) p)
    (s : Finset (Fin l)) :
    Flexible T (sandwich s M) (localCost s.card p c) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : sandwich ∅ M = M := by funext w v; simp [sandwich,section_empty]
    rw [e,localCost,Finset.card_empty,pow_zero,one_mul]
    exact hm.more (by omega)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,sandwich_more hi]
    have he : Function.Injective (fun k : Fin q => (k.val:F)) :=
      fun a b e => Fin.ext (hf _ _ a.isLt.le b.isLt.le e)
    have hn : ∀ b : Fin q → F, Encoded T (blend b (piece F I Y i)) p := by
      intro b
      rw [section_blend]
      exact (hp _).many
    exact (ih.conjugate h2 (piece F I Y i) (fun v => v i) _ he hn
      (piece_square h2 i) (piece_comm i) (fun w v => h.after s w v i)).more
        (local_price _ _ _)

end Fast.Cascade
