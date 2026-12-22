module

public import RangeMode.AgBudget

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A finite branch on a semantic value. The alternatives are compiled
as blocks of the program. Their selection cost is included in t. -/
structure Switch {α : Type} {I : Type} (e : Env I) (x : I → α) (t : I → Nat) : Prop where
  cases : ∀ {J : Type} {g : Env J} {f : J → I} {y s : J → Nat}, Refines e g f → (∀ j, t (f j)≤s j) →
    (∀ {K : Type} {b : Env K} {u : K → J}, Refines g b u →
      ∀ a, (∀ j, x (f (u j))=a) → Eval b (fun i => y (u i)) (fun i => s (u i))) →
    Eval g y s

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {t n : I → Nat}
  {α β γ : Type} {x : I → α} {y : I → β} {z : I → Nat}

theorem Switch.pull (h : Switch e x t) (hf : Refines e g f) :
    Switch g (fun i => x (f i)) (fun i => t (f i)) :=
  ⟨fun hg ht hb => h.cases (hf.trans hg) ht hb⟩

theorem Switch.mono (h : Switch e x t) (ht : ∀ i, t i≤z i) : Switch e x z :=
  ⟨fun hf hs hb => h.cases hf (fun i => Nat.le_trans (ht _) (hs i)) hb⟩

theorem Switch.map (h : Switch e x t) (F : α → β) : Switch e (fun i => F (x i)) t := by
  constructor
  intro J g f w s hf ht' hb
  apply h.cases hf ht'
  intro K b u hu a he
  exact hb hu (F a) (fun j => congrArg F (he j))

theorem Switch.zip (h : Switch e x t) (k : Switch e y t) (F : α → β → γ) :
    Switch e (fun i => F (x i) (y i)) t := by
  constructor
  intro J g f w s hf ht' hb
  apply h.cases hf ht'
  intro K b u hu a ha
  apply k.cases (hf.trans hu) (fun i => ht' (u i))
  intro L c v hv d hd
  exact hb (hu.trans hv) (F a d) (fun i => by rw [ha (v i),hd i])

theorem Switch.congr (h : Switch e x t) {w : I → α} (he : ∀ i, x i=w i) :
    Switch e w t := funext he ▸ h

theorem Switch.nat (h : Switch e n t) (hw : Word e n) : Eval e n t := by
  apply h.cases (Refines.refl e) (fun i => Nat.le_refl _)
  intro J g f hf a ha
  exact ((Know.lit a (e:=g) (fun j => by rw [←ha j]; exact hw.pull hf j)).congr
    (fun j => (ha j).symm)).eval _

theorem Switch.int {x' : I → Int} (h : Switch e (α:=Int) x' t) : RingEval e x' t := by
  apply h.cases (Refines.refl e) (fun i => Nat.le_refl _)
  intro J g f hf a ha
  apply (Know.eval (RingKnow.lit g a) _).congr
  intro i; rw [hf.same,←ha i]; rfl

theorem Switch.const (e : Env I) (a : α) (t : I → Nat) : Switch e (fun _ => a) t :=
  ⟨fun _ _ k => k (Refines.refl _) a (fun _ => rfl)⟩

theorem Know.switch (t : I → Nat) (hn : Know e n) (he : Room e) {P : Nat} (hp : ∀ i, n i<P) :
    Switch e n t := by
  induction P generalizing I with
  | zero =>
    exact (Switch.const e 0 _).congr (fun i => False.elim (Nat.not_lt_zero _ (hp i)))
  | succ P ih =>
    constructor
    intro J g f w s hf ht' hb
    have hk := hn.pull hf
    apply Eval.casesLE hk (Know.zero g)
    · exact hb (g.on_refines Subtype.val) 0 (fun j => Nat.eq_zero_of_le_zero j.property)
    let g' := g.cut (fun i => 0<n (f i))
    have hg : Refines g g' Subtype.val := g.on_refines _
    have hs := ((hk.pull hg).sub (he.pull (hf.trans hg)).one)
    have ht := ih (e:=g') (fun i => t (f i.val)) hs (he.pull (hf.trans hg)) (fun i => by
      have := hp (f i.val); have := i.property; omega)
    apply ht.cases (Refines.refl g') (fun i => ht' i.val)
    intro K b u hu a ha
    apply hb (hg.trans hu) (a+1)
    intro i
    have := ha i
    have pos := (u i).property
    simp only [id_eq] at this
    omega


theorem Eval.switch (hn : Eval e n t) (he : Room e) {P : Nat} (hp : ∀ i, n i<P) :
    Switch e n t := by
  constructor
  intro J g f y s hf ht' hb
  apply ((hn.pull hf).mono ht').letVal
  intro b hu hk
  have h := hk.switch (fun i => t (f i)) (he.pull (hf.trans hu)) (fun i => hp (f i))
  apply h.cases (Refines.refl b) ht'
  intro K c r hr a ha
  exact hb (hu.trans hr) a ha

end RangeMode.AG
