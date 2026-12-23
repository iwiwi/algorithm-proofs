module

public import Fast.Letters

@[expose] public section
namespace Fast

theorem avoid_exists {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (bad : B → A → Prop) [∀ i, DecidablePred (bad i)] {r : ℕ}
    (hr : Fintype.card B < r)
    (h : ∀ i, Fintype.card {x // bad i x} * r ≤ Fintype.card A) :
    ∃ x, ∀ i, ¬bad i x := by
  classical
  let s (i : B) := Finset.univ.filter (bad i)
  have hl : (Finset.univ.biUnion s).card * r < Fintype.card A * r := by
    calc
      _ ≤ (∑ i, (s i).card) * r := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ i, (s i).card*r := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : B, Fintype.card A := Finset.sum_le_sum fun i _ => by
        simpa only [s,Fintype.card_subtype] using h i
      _ = Fintype.card A * Fintype.card B := by simp [mul_comm]
      _ < _ := Nat.mul_lt_mul_of_pos_left hr Fintype.card_pos
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (Finset.univ.biUnion s).card < (Finset.univ : Finset A).card from
      by rw [Finset.card_univ]; exact Nat.lt_of_mul_lt_mul_right hl)
  exact ⟨x,fun i hi => hx (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)⟩

theorem first_terms (x y k : ℕ) :
    x^(k+1) + (k+1)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (x^(k+1)+(k+1)*y*x^k)*(x+y) := by
        rw [show (x^(k+1)+(k+1)*y*x^k)*(x+y) =
          x^(k+1+1)+(k+1+1)*y*x^(k+1)+(k+1)*y*y*x^k by ring]
        exact Nat.le_add_right _ _
      _ ≤ (x+y)^(k+1)*(x+y) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem miss_prob {a b k : ℕ} (h : a+b ≤ b*k) (d : ℕ) :
    a^((k+1)*d) * 2^d ≤ (a+b)^((k+1)*d) := by
  rw [pow_mul,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ = a^(k+1)+a*a^k := by ring
    _ ≤ a^(k+1)+(k+1)*b*a^k := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by rw [Nat.mul_comm _ b,Nat.mul_add]; omega)) _
    _ ≤ _ := first_terms a b k

theorem hit_all {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (good : B → A → Prop) [∀ i, DecidablePred (good i)] {d k : ℕ}
    (hd : Fintype.card B < 2^d)
    (h : ∀ i, Fintype.card A ≤ Fintype.card {x // good i x} * k) :
    ∃ f : Fin ((k+1)*d) → A, ∀ i, ∃ j, good i (f j) := by
  classical
  let n := (k+1)*d
  let bad (i : B) (f : Fin n → A) := ∀ j, ¬ good i (f j)
  have e (i : B) : Fintype.card {f // bad i f} * 2^d ≤ Fintype.card (Fin n → A) := by
    let p := fun x => ¬good i x
    have hc : Fintype.card {x // p x} + Fintype.card {x // good i x} = Fintype.card A := by
      rw [Fintype.card_subtype_compl,Nat.sub_add_cancel (Fintype.card_subtype_le _)]
    let g (f : {f // bad i f}) : Fin n → {x // p x} := fun j => ⟨f.val j,f.property j⟩
    have hi : Function.Injective g := fun _ _ hh =>
      Subtype.ext (funext fun j => congrArg Subtype.val (congrFun hh j))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective g hi))
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← hc]
    exact miss_prob (hc.le.trans (h i)) d
  obtain ⟨f,hf⟩ := avoid_exists bad hd e
  exact ⟨f,fun i => by by_contra! he; exact hf i he⟩

namespace Letters

variable {l q d : ℕ}

theorem sep_many (v w : Label l q) [DecidablePred (fun b => Separates b v w)] :
    Fintype.card (Split l q) ≤ Fintype.card {b // Separates b v w} * 2^(2*l) := by
  let colorize (b : Split l q) : Split l q := fun p =>
    if p.2 = v p.1 then true else if p.2 = w p.1 then false else b p
  have h (b : Split l q) : Separates (colorize b) v w := by
    intro i hn
    simp [colorize,Ne.symm hn]
  let g (b : Split l q) : {b // Separates b v w} × ((Fin l → Bool) × (Fin l → Bool)) :=
    (⟨colorize b,h b⟩,(fun i => b (i,v i)),(fun i => b (i,w i)))
  have hi : Function.Injective g := by
    intro b b' he
    have he' : colorize b = colorize b' := congrArg (fun a => a.1.val) he
    funext ⟨i,a⟩
    by_cases hv : a = v i
    · subst a; exact congrArg (fun x => x.2.1 i) he
    by_cases hw : a = w i
    · subst a; exact congrArg (fun x => x.2.2 i) he
    simpa [colorize,hv,hw] using congrFun he' (i,a)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    two_mul,pow_add] using Fintype.card_le_of_injective g hi

theorem sep_exists (hd : q^l * q^l < 2^d) :
    ∃ f : Fin ((2^(2*l)+1)*d) → Split l q, ∀ v w : Label l q, ∃ j, Separates (f j) v w := by
  classical
  obtain ⟨f,hf⟩ := hit_all (fun i : Label l q × Label l q => fun b => Separates b i.1 i.2)
    (d:=d) (by simpa only [Fintype.card_prod,Label,Fintype.card_fun,Fintype.card_fin] using hd)
    (fun i => sep_many i.1 i.2)
  exact ⟨f,fun v w => hf (v,w)⟩

end Letters
end Fast
