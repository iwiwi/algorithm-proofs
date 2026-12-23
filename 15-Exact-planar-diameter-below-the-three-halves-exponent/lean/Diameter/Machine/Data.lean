module

public import Diameter.Machine.Sequences

@[expose] public section

/-!
# Products, alternatives and zero-cost changes of representation
-/

namespace Diameter.Machine.Paid

universe w v

variable {α : Type w} {β : Type v} {A : Shape α} {B : Shape β}
  {k l q r : Nat} {d e : Bill} {p u : Code} {s : Word} {x : α} {y : β}

theorem nothing (s : Word) (A : Shape α) :
    Paid A.option none 0 (.lit 0) s 0 0 := atom _ _ _ _ rfl

theorem something (a : Paid A x k p s q d) :
    Paid A.option (some x) (plus 0 k) (.op .pair (.lit 1) p) s (max 0 q) (0+d) :=
  (pair (number s 1) a).retag _ _ (fun _ h => h)

theorem inl (B : Shape β) (a : Paid A x k p s q d) :
    Paid (A.sum B) (Sum.inl x) (plus 0 k) (.op .pair (.lit 0) p) s (max 0 q) (0+d) :=
  (pair (number s 0) a).retag _ _ (fun _ h => h)

theorem inr (A : Shape α) (b : Paid B y k p s q d) :
    Paid (A.sum B) (Sum.inr y) (plus 0 k) (.op .pair (.lit 1) p) s (max 0 q) (0+d) :=
  (pair (number s 1) b).retag _ _ (fun _ h => h)

theorem work {x : Meter α} (a : Paid A.meter x k p s q d) :
    Paid A x.out k p s q d := a

theorem unit (x : Unit) (s : Word) :
    Paid .unit x 0 (.lit 0) s 0 0 := atom _ _ _ _ trivial

theorem finVal {n : Nat} {x : Fin n} (a : Paid (.fin n) x k p s q d) :
    Paid .nat x.val k p s q d := a

theorem subVal {P : α → Prop} {x : Subtype P} (a : Paid (A.sub P) x k p s q d) :
    Paid A x.val k p s q d := a

theorem defaultVal {i : Inhabited α} (a : Paid A.inhabited i k p s q d) :
    Paid A (@Inhabited.default α i) k p s q d := a

theorem finEq {n : Nat} {x y : Fin n} (a : Paid (.fin n) x k p s q d)
    (b : Paid (.fin n) y l u s r e) :
    Paid (.decision (x = y)) inferInstance (plus k l) (.op .eq p u) s (max q r) (d+e) := by
  apply (neq (finVal a) (finVal b)).retag
  intro v h
  change v = Word.bit (decide (x = y))
  change v = Word.bit (decide (x.val = y.val)) at h
  simpa only [Fin.val_inj] using h

theorem strengthen (a : Paid A x k p s q 0) (t : q ≤ r) :
    Paid A x k p s r 0 := a.up (Nat.le_refl _) t

theorem slotZero (A : Shape α) (x : α) (k : Nat) (s : Word) (i : Nat)
    (h : A.atGrade k x (s.atPos i)) (pure : ∀ w, A.atGrade k x w → A.atGrade 0 x w) :
    Paid A x i (.slot i) s 0 0 := by
  simpa only [Nat.zero_add] using slot A x 0 s i (pure _ h)

end Diameter.Machine.Paid

namespace Diameter.Machine

universe u
theorem Paid.normalize {α : Type u} {A : Shape α} {x : α} {k q : Nat} {d : Bill} {p : Code} {s : Word}
    (a : Paid A x k p s q d) (r : Nat) (e : Bill) (i : q ≤ r) (j : d = e) :
    Paid A x k p s r e := j ▸ a.up (Nat.le_refl _) i

theorem switchLe (P : Prop) (D : Decidable P) (m : P → Nat) (n : ¬P → Nat) (c : Nat)
    (l : ∀ h, m h ≤ c) (r : ∀ h, n h ≤ c) : @dite Nat P D m n ≤ c := by
  cases D with
  | isTrue h => exact l h
  | isFalse h => exact r h

end Diameter.Machine

namespace Diameter.Machine

universe u v

def Shape.blank (α : Type u) : Shape α := .base (fun _ _ => True)

def Shape.fields {α : Type u} (β : α → Type v) (R : ∀ x, Shape (β x))
    (f : ∀ x, β x) (t : Shape α) : Shape α where
  atGrade k x v := (R x).atGrade k (f x) v.left ∧ t.atGrade k x v.right
  up h q := ⟨(R _).up h q.1,t.up h q.2⟩

theorem Paid.extract {α : Type u} {β : Type v} {A : Shape α}
    {x : α} {k q : Nat} {d : Bill} {p : Code} {s : Word}
    (a : Paid A x k p s q d) (n : Nat) (B : Shape β) (y : β)
    (h : ∀ v, A.atGrade k x v → B.atGrade k y (v.atPos n)) :
    Paid B y (k+n+2) (.enter p (.slot n)) s q d := by
  intro z
  obtain ⟨v,g,i⟩ := a z
  refine ⟨_,(Runs.enter g .slot).more ?_,B.up (Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_add_right ..)) (h v i)⟩
  simp only [time,allow,Nat.add_mul,Nat.mul_add]
  omega

end Diameter.Machine
