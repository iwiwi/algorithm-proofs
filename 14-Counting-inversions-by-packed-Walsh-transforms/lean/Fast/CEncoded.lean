module

public import Fast.Batch
public import Fast.Spectrum

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F R W X Y I : Type} [Field F] [Fintype R] [Fintype W] [Fintype X]
  {T : Mat F R W} {M N : Mat F X X} {c d : ℕ}

/-- Act on a batch of ordinary rows after taking linear combinations T of them.
Output the same linear combinations of the new rows. Charge per stored scalar. -/
def Encoded (T : Mat F R W) (M : Mat F X X) (c : ℕ) :=
  ∃ p : Map F (W × X) (W × X),
    Cost p (Fintype.card (W × X)*c) ∧
    ∀ x : R × X → F, p (expand T x) = expand T (rows M x)

namespace Encoded

theorem more (h : Encoded T M c) (hc : c ≤ d) : Encoded T M d := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.more (Nat.mul_le_mul_left _ hc),he⟩

theorem plain (h : Rate M c) : Encoded T M c := by
  refine ⟨rows M,?_,rows_expand M T⟩
  rw [Fintype.card_prod,Nat.mul_assoc]
  exact cost_rows h

theorem mul (h : Encoded T M c) (g : Encoded T N d) : Encoded T (N ⊚ M) (c+d) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := g
  rw [Encoded,Nat.mul_add]
  refine ⟨_,hp.comp hq,fun x => ?_⟩
  rw [he,hf,rows_mul]

theorem mix (h : Encoded T M c) (g : Encoded T N d) (a b : F) :
    Encoded T (fun i j => a*M i j + b*N i j) (c+d+1) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hf⟩ := g
  rw [Encoded,Nat.mul_add,Nat.mul_one,Nat.mul_add]
  refine ⟨_,hp.mix hq (fun _ => a) (fun _ => b),fun x => ?_⟩
  rw [he,hf,← rows_expand,← rows_expand,← rows_expand]
  funext i
  simp only [rows,act,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

theorem add (h : Encoded T M c) (g : Encoded T N d) :
    Encoded T (M+N) (c+d+1) := by
  simpa only [one_mul,Pi.add_def] using h.mix g 1 1

theorem sum [Fintype I] {A : I → Mat F X X} (h : ∀ i, Encoded T (A i) c) :
    Encoded T (fun x y => ∑ i, A i x y) (Fintype.card I*c+Fintype.card I+1) := by
  choose p hp he using h
  refine ⟨_,(Cost.sum hp).more (le_of_eq (by ring)),fun x => ?_⟩
  funext i
  simp only [he,← rows_expand,rows,act,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem re [Fintype Y] (h : Encoded T M c) (e : Y ≃ X) : Encoded T (Mat.re M e e) c := by
  obtain ⟨p,hp,he⟩ := h
  rw [Encoded,Fintype.card_prod,Fintype.card_congr e,← Fintype.card_prod]
  refine ⟨_,(hp.pre (fun t => (t.1,e.symm t.2))).post (fun t => (t.1,e t.2)),fun x => ?_⟩
  change (fun i : W × Y => p (expand T (fun t : R × X => x (t.1,e.symm t.2))) (i.1,e i.2)) = _
  rw [he,← rows_expand,← rows_expand]
  funext i
  exact (act_re M e e (fun y => expand T x (i.1,y)) i.2).symm

theorem many [Fintype I] [DecidableEq I] (h : Encoded T M c) :
    Encoded T (idm F I ⊠ M) c := by
  obtain ⟨p,hp,he⟩ := h
  have hv := hp.slices (fun (i : I) t => (t.1,i,t.2))
    (fun t : W × I × X => t.2.1) (fun t => (t.1,t.2.2))
  refine ⟨_,hv.more (le_of_eq (by simp only [Fintype.card_prod]; ring)),fun x => ?_⟩
  funext i
  change p (expand T (fun t : R × X => x (t.1,i.2.1,t.2))) (i.1,i.2.2) = _
  rw [he,← rows_expand,← rows_expand]
  simp only [rows,act_kron,act_id]
  rfl

end Encoded

end Fast.Cascade
