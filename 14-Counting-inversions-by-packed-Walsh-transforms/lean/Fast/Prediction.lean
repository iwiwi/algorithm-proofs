module

public import Fast.Interpolation

@[expose] public section
namespace Fast
open Mat

variable {F X Y : Type} [Field F] {c d n : ℕ}

theorem Cost.mix [Fintype Y] {f g : Map F X Y} (h : Cost f c) (k : Cost g d)
    (a b : Y → F) :
    Cost (fun x i => a i*f x i + b i*g x i) (c+d+Fintype.card Y) := by
  intro Ω x
  apply ((h x).pair (k x)).trans
  rw [← Nat.mul_one (Fintype.card Y)]
  apply Can.each
  intro i
  exact Can.combine (x:=fun ω => f (x ω) i) (y:=fun ω => g (x ω) i)
    (.inl ⟨i,rfl⟩) (.inr ⟨i,rfl⟩) (a i) (b i) (fun _ => rfl)

variable [Fintype X]

/-- Evaluate the inner argument only once. -/
theorem Cost.update {f g : Map F X X} (h : Cost f c) (k : Cost g d)
    (a b : F) :
    Cost (fun x i => (g (f x) i + (-a)*f x i) + b*x i)
      (c+d+Fintype.card X+Fintype.card X) := by
  intro Ω x
  have e := (h x).keep
  have u := k.apply (S:=Set.range (fun i ω => x ω i) ∪ Set.range (fun i ω => f (x ω) i))
    (fun ω => f (x ω)) (fun i => .inr ⟨i,rfl⟩)
  let y := fun i ω => g (f (x ω)) i + (-a)*f (x ω) i
  have r : Can (Set.range (fun i ω => x ω i) ∪
      ((Set.range (fun i ω => x ω i) ∪ Set.range (fun i ω => f (x ω) i)) ∪
       Set.range (fun i ω => g (f (x ω)) i))) (Set.range y) (Fintype.card X) := by
    rw [← Nat.mul_one (Fintype.card X)]
    exact Can.each fun i => Can.combine (x:=fun ω => g (f (x ω)) i) (y:=fun ω => f (x ω) i)
      (.inr (.inr ⟨i,rfl⟩)) (.inr (.inl (.inr ⟨i,rfl⟩))) 1 (-a) (by simp [y])
  have w := (e.trans u.keep).keep.trans r
  apply w.step
  rw [← Nat.mul_one (Fintype.card X)]
  exact Can.each fun i => Can.combine (x:=y i) (y:=fun ω => x ω i)
      (.inr ⟨i,rfl⟩) (.inl ⟨i,rfl⟩) 1 b (by simp [y])

def Spectral (E : Mat F X X) (P : Map F X X) (s : X → F) :=
  ∀ x i, act E (P x) i = s i * act E x i

variable {E : Mat F X X} {P Q : Map F X X} {s z : X → F}

theorem act_mix (E : Mat F X X) (x y : X → F) (a b : F) (i : X) :
    act E (fun j => a*x j + b*y j) i = a*act E x i + b*act E y i := by
  simp only [act,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Fintype.sum_congr <;> intro j <;> ring

theorem horner_cost {f : F → F} (h : Horner f n) (hp : Cost P c) (he : Spectral E P s) :
    ∃ Q, Cost Q (n*(c+2*Fintype.card X)+Fintype.card X) ∧
      Spectral E Q (fun i => f (s i)) := by
  induction h with
  | nil =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · simp only [Nat.zero_mul,Nat.zero_add]
      apply (Cost.two (F:=F) (fun _ => 0) (fun _ => 0) (id : X → X) id).eq
      intros; simp
    · intro x i; simp [act]
  | @step f n a b h ih =>
    obtain ⟨Q,hq,hs⟩ := ih
    refine ⟨_,(hq.update hp a b).more (le_of_eq (by ring)),?_⟩
    intro x i
    have u := act_mix E (fun k => 1*P (Q x) k + (-a)*Q x k) x 1 b i
    rw [act_mix E (P (Q x)) (Q x) 1 (-a),he,hs] at u
    simp only [one_mul] at u
    rw [u]
    ring

theorem spectral_scale (he : Spectral E P s) (b : F) :
    Spectral E (fun x i => b*P x i) (fun i => b*s i) := by
  intro x i
  rw [mul_assoc,← he]
  simp only [act,Finset.mul_sum]
  apply Fintype.sum_congr
  intro j; ring

variable {J : Type} [Fintype J] {m g : ℕ}

theorem predict (h2 : (2:F) ≠ 0) (hf : Large F (Fintype.card J))
    (e : X → Bits J)
    (f : (J → F) → Map F X X) (hc : ∀ b, Cost (f b) c)
    (he : ∀ b, Spectral E (f b) (fun i => ∑ j, b j * chi F (e i j)))
    (g : ℕ) (r : Bits J) :
    ∃ P a, Cost P ((2*g+1)*(c+2*Fintype.card X)+2*Fintype.card X) ∧ Spectral E P a ∧
      ∀ i, Near (Fintype.card J) g (ones (e i + r)) → a i = chi F (∑ j, e i j) := by
  let b (j : J) := chi F (r j)
  let y (i : X) := (Fintype.card J:F)-2*↑(ones (e i+r))
  have h : Spectral E (f b) y := by
    have k (i : X) : (∑ j, b j * chi F (e i j)) = y i := by
      simp only [b,← chi_add]
      rw [show (fun j => chi F (r j+e i j)) =
        (fun j => chi F ((e i+r) j)) by funext j; simp [add_comm],sum_signs]
    simpa only [k] using he b
  obtain ⟨p,hp,hw⟩ := on_window h2 hf g
  obtain ⟨Q,hq,hu⟩ := horner_cost hp (hc b) h
  let t := chi F (∑ j, r j)
  refine ⟨_,_,(hq.scalar (fun _ => t)).more ?_,spectral_scale hu t,?_⟩
  · rw [Nat.add_assoc,← Nat.two_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (window_size _ _)) _
  · intro i hi
    have hh : p (y i) = chi F (↑(ones (e i+r) : ℕ) : Bit) := hw _ (ones_le _) hi
    rw [hh,← sum_bit,Pi.add_def,Finset.sum_add_distrib]
    unfold t
    rw [← chi_add,add_left_comm,bit_twice,add_zero]

end Fast
