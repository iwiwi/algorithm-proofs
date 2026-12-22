module

public import RangeMode.AgCombine

@[expose] public section

namespace RangeMode.AG
open RAM Machine

theorem log_test (x j : Nat) : 2≤x/2^j ↔ j<x.log2 := by
  by_cases hx : x=0
  · simp [hx]
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),←Nat.pow_succ',←Nat.le_log2 hx]
  rfl

variable {I : Type} {e : Env I} {x n t : I → Nat}

theorem Know.logSteps (hx : Know e x) (he : Room e) (hn : Know e n) (hw : Word e n)
    (hl : ∀ i, (x i).log2≤n i) :
    Eval e (fun i => (x i).log2) n := by
  let a := fun i j => Min.min j (x i).log2
  have st : Know e (fun i => a i 0) := (Know.zero _).congr (by intro i; unfold a; omega)
  have next : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Know g (fun i => a (f i) (j i)) → Know g (fun i => a (f i) (j i+1)) := by
    intro J g f j hf hj hjn ha
    have hg := he.pull hf
    have h := hj.add hg.one (fun i => by
      rw [hf.same]
      exact Nat.lt_of_le_of_lt (hjn i) (hw _))
    apply (hg.two.leIf ((hx.pull hf).shr hj) h ha).congr
    intro i; unfold a; simp only [log_test]; split <;> omega
  have h := sweep (t:=fun _ => 0) he hn st next
  exact (h.mono (s:=n) (fun _ => Nat.le_of_eq (Nat.mul_one _))).congr
    (fun _ => Nat.min_eq_right (hl _))

theorem Eval.logSteps (hx : Eval e x t) (he : Room e) (hn : Know e n) (hw : Word e n)
    (hl : ∀ i, (x i).log2≤n i) (ht : ∀ i, n i≤t i) :
    Eval e (fun i => (x i).log2) t := by
  apply hx.letVal
  intro g hf h
  exact (h.logSteps (he.pull hf) (hn.pull hf)
    (fun i => by rw [hf.same]; exact hw _) hl).mono ht

end RangeMode.AG
