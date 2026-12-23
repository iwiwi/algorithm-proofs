module

public import Fast.Tail
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Fast

open Function

/-- For a fixed list of distinct positions count the samples that are bad
in all those positions. The proof stores the removed values explicitly. -/
theorem all_bad {A R T : Type} [Fintype A] [Fintype R] [Fintype T] [Nonempty A]
    [DecidableEq R] [DecidableEq T] (p : A → Prop) [DecidablePred p]
    (e : T → R) [DecidablePred (fun f : R → A => Injective e ∧ ∀ i, p (f (e i)))] {c : ℕ}
    (h : Fintype.card {a // p a} * c ≤ Fintype.card A) :
    Fintype.card {f : R → A // Injective e ∧ ∀ i, p (f (e i))} * c^(Fintype.card T)
      ≤ Fintype.card (R → A) := by
  classical
  let B := {f : R → A // Injective e ∧ ∀ i, p (f (e i))}
  let C := {a // p a}
  let u (x : B × (T → A)) : (R → A) × (T → C) :=
    (extend e x.2 x.1.val,fun i => ⟨x.1.val (e i),x.1.property.2 i⟩)
  have hi : Injective u := by
    intro x y eq
    have he := x.1.property.1
    have h1 : extend e x.2 x.1.val = extend e y.2 y.1.val := congrArg Prod.fst eq
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        exact congrArg (fun z => (z.2 i).val) eq
      simpa only [extend_apply' _ _ _ hj] using congrFun h1 j
    · funext i
      simpa only [he.extend_apply] using congrFun h1 (e i)
  have hb := Fintype.card_le_of_injective u hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α:=T) (β:=A),
    Fintype.card_fun (α:=T) (β:=C)] at hb
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=Fintype.card T)
    (Fintype.card_pos (α:=A)))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem sample_exists {A R X : Type} [Fintype A] [Nonempty A] [Fintype R] [Fintype X]
    [DecidableEq R] (p : X → A → Prop) [∀ i, DecidablePred (p i)] {c t : ℕ}
    (h : ∀ x, Fintype.card {a // p x a} * c ≤ Fintype.card A)
    (hsize : Fintype.card X * Fintype.card R ^ t < c^t) :
    ∃ f : R → A, ∀ x, (Finset.univ.filter fun r => p x (f r)).card ≤ t := by
  classical
  let bad := fun (i : X × (Fin t → R)) (f : R → A) =>
    Injective i.2 ∧ ∀ j, p i.1 (f (i.2 j))
  obtain ⟨f,hf⟩ := avoid_exists bad (r:=c^t)
    (by simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using hsize)
    (fun i => by simpa only [bad,Fintype.card_fin] using all_bad (p i.1) i.2 (h i.1))
  refine ⟨f,fun x => ?_⟩
  by_contra! hn
  let s := Finset.univ.filter fun r => p x (f r)
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card s by rw [Fintype.card_fin,Fintype.card_coe]; exact hn.le)
  exact hf (x,fun i => (e i).val) ⟨Subtype.val_injective.comp e.injective,fun j =>
    (Finset.mem_filter.mp (e j).property).2⟩

instance (m g a : ℕ) : Decidable (Near m g a) := by unfold Near; infer_instance

def exceptions {J R : Type} [Fintype J] [Fintype R]
    (g : ℕ) (s : R → Bits J) (x : Bits J) :=
  Finset.univ.filter fun r => ¬Near (Fintype.card J) g (ones (x+s r))

theorem shifts {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {k d r : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hs : 2*Fintype.card J ≤ k*k) (hd : 16*r ≤ 2^d) :
    ∃ s : Fin r → Bits J, ∀ x, (exceptions (k*d) s x).card ≤ Fintype.card J := by
  let m := Fintype.card J
  let p := fun (x y : Bits J) => ¬Near m (k*d) (ones (x+y))
  have e (x : Bits J) : Fintype.card {y // p x y} * (4*r) ≤ Fintype.card (Bits J) := by
    rw [Fintype.card_fun,ZMod.card]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [Nat.mul_left_comm,← Nat.mul_assoc 4,show 4*4=16 by decide]
    exact (Nat.mul_le_mul_left _ hd).trans (far_count x hk hs d)
  apply sample_exists (R:=Fin r) p e
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,← mul_pow]
  exact Nat.pow_lt_pow_left (by omega) (ne_of_gt Fintype.card_pos)

end Fast
