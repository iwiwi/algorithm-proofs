module
public import Reach.JobContext

@[expose] public section

/-! Bounded natural arithmetic and comparison of computed values. Only order branches implement case analysis. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem bounded.natOut (h : bounded Γ.size a) :
    ∃ c, ∀ i, a i < words (Γ.size i) c := h

theorem bounded.add (h : bounded Γ.size a) (k : bounded Γ.size b) :
    bounded Γ.size (fun i => a i + b i) := by
  obtain ⟨c,f⟩ := h.natOut
  obtain ⟨d,g⟩ := k.natOut
  refine ⟨max c d+1,fun i => ?_⟩
  have x := Nat.lt_of_lt_of_le (f i) (words_mono _ (Nat.le_max_left c d))
  have y := Nat.lt_of_lt_of_le (g i) (words_mono _ (Nat.le_max_right c d))
  have z := words_double (Γ.size i) (max c d)
  exact Nat.lt_of_lt_of_le (by omega : a i + b i < 2*words (Γ.size i) (max c d)) z

theorem bounded.mul (h : bounded Γ.size a) (k : bounded Γ.size b) :
    bounded Γ.size (fun i => a i * b i) := by
  obtain ⟨c,f⟩ := h.natOut
  obtain ⟨d,g⟩ := k.natOut
  refine ⟨c+d,fun i => ?_⟩
  change a i * b i < _
  rw [words,Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (f i) (g i)

theorem bounded.le (h : bounded Γ.size b) (k : ∀ i, a i ≤ b i) : bounded Γ.size a :=
  let ⟨c,f⟩ := h.natOut
  ⟨c,fun i => Nat.lt_of_le_of_lt (k i) (f i)⟩

theorem Quick.calcBoth (h : Quick Γ a) (k : Quick Γ b) (op : Model.BOp)
    (t : ∀ i, op = .minus → b i ≤ a i) (c : bounded Γ.size (fun i => binary op (a i) (b i))) :
    Quick Γ (fun i => binary op (a i) (b i)) := by
  obtain ⟨d,u⟩ := c.natOut
  exact Makes.follow (h.pair k) (.math op) ⟨d,fun i => ⟨_,.math (t i) (u i),bill_pos ..⟩⟩

theorem Quick.add (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => a i+b i) :=
  h.calcBoth k .plus (fun _ h => nomatch h) (h.bound.add k.bound)

theorem Quick.succ (h : Quick Γ a) : Quick Γ (fun i => a i+1) := h.add (constant _ 1)

theorem Quick.diff (h : Quick Γ a) (k : Quick Γ b) (t : ∀ i, b i ≤ a i) :
    Quick Γ (fun i => a i-b i) :=
  h.calcBoth k .minus (fun i _ => t i) (h.bound.le fun _ => Nat.sub_le ..)

theorem Quick.mul (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => a i*b i) :=
  h.calcBoth k .times (fun _ h => nomatch h) (h.bound.mul k.bound)

theorem Quick.div (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => a i/b i) :=
  h.calcBoth k .div (fun _ h => nomatch h) (h.bound.le fun _ => Nat.div_le_self ..)

theorem Quick.mod (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun i => a i%b i) :=
  h.calcBoth k .mod (fun _ h => nomatch h) (h.bound.le fun _ => Nat.mod_le ..)

theorem Quick.leCases (h : Quick Γ a) (k : Quick Γ b)
    (p : Makes (Γ.on (fun i => a i ≤ b i)) (fun i => f i.val) (fun i => m i.val))
    (q : Makes (Γ.on (fun i => ¬a i ≤ b i)) (fun i => f i.val) (fun i => m i.val)) :
    Makes Γ f m := by
  obtain ⟨p,c,v⟩ := p
  obtain ⟨q,d,u⟩ := q
  have pre := (h.pair (k.pair (identity Γ))).cost m
  refine pre.follow (.cond p q) ⟨max c d+1,?_⟩
  intro i
  have z := bill_double (Γ.size i) (max c d) (m i)
  have pos := bill_pos (Γ.size i) (max c d) (m i)
  by_cases e : a i ≤ b i
  · obtain ⟨t,g,l⟩ := v.stronger (Nat.le_max_left c d) ⟨i,e⟩
    change t ≤ bill (Γ.size i) (max c d) (m i) at l
    exact ⟨_,.yes e (g.widen (words_mono _ (Nat.le_succ _))),by omega⟩
  obtain ⟨t,g,l⟩ := u.stronger (Nat.le_max_right c d) ⟨i,e⟩
  change t ≤ bill (Γ.size i) (max c d) (m i) at l
  exact ⟨_,.no e (g.widen (words_mono _ (Nat.le_succ _))),by omega⟩

end Reach.Alg
