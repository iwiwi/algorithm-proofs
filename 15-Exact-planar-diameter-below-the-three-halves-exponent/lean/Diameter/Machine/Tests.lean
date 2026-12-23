module

public import Diameter.Machine.Arithmetic

@[expose] public section

/-!
# Test and branch rules
-/

namespace Diameter.Machine

namespace Paid

universe w

variable {k l q r : Nat} {d e : Bill} {p u : Code} {s : Word}

local macro "comparison" : tactic => `(tactic| (
  simp only [Shape.int,Shape.nat,Shape.bool,Shape.byValue,Shape.base,Shape.decision] at *
  subst_vars))

section

variable {x y : Nat}

theorem nlt (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid (Shape.decision (x < y)) inferInstance (plus k l) (.op .lt p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; simp [Op.act,Word.number,Word.num])

theorem nle (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid (Shape.decision (x ≤ y)) inferInstance (plus k l) (.op .le p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; simp [Op.act,Word.number,Word.num])

theorem neq (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid (Shape.decision (x = y)) inferInstance (plus k l) (.op .eq p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; simp [Op.act,Word.number,Word.num, Int.ofNat_inj])

end

section

variable {x y : Int}

theorem ilt (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid (Shape.decision (x < y)) inferInstance (plus k l) (.op .lt p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; rfl)

theorem ile (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid (Shape.decision (x ≤ y)) inferInstance (plus k l) (.op .le p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; rfl)

theorem ieq (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid (Shape.decision (x = y)) inferInstance (plus k l) (.op .eq p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; rfl)

end

section

variable {x y : Bool}

theorem beq (a : Paid Shape.bool x k p s q d) (b : Paid Shape.bool y l u s r e) :
    Paid (Shape.decision (x = y)) inferInstance (plus k l) (.op .eq p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; cases x <;> cases y <;> rfl)

end

theorem testBit {P : Prop} {D : Decidable P} (a : Paid (.decision P) D k p s q d) :
    Paid .bool (@Decidable.decide P D) k p s q d := a

theorem bNot {x : Bool} (a : Paid .bool x k p s q d) :
    Paid .bool (!x) (k+2) (.op .eq p (.lit 0)) s q d :=
  un _ a _ _ (fun v h => by comparison; cases x <;> rfl)

theorem bAnd {x y : Bool} (a : Paid .bool x k p s q d) (b : Paid .bool y l u s r e) :
    Paid .bool (x && y) (plus k l) (.op .mul p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; cases x <;> cases y <;> rfl)

theorem bOr {x y : Bool} (a : Paid .bool x k p s q d) (b : Paid .bool y l u s r e) :
    Paid .bool (x || y) (plus k l) (.op .max p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by comparison; cases x <;> cases y <;> rfl)

theorem dNot {P : Prop} {D : Decidable P} (a : Paid (.decision P) D k p s q d) :
    Paid (.decision (¬P)) (@instDecidableNot P D) (k+2) (.op .eq p (.lit 0)) s q d := by
  cases D <;> exact bNot (testBit a)

theorem dAnd {P Q : Prop} {D : Decidable P} {F : Decidable Q}
    (a : Paid (.decision P) D k p s q d) (b : Paid (.decision Q) F l u s r e) :
    Paid (.decision (P ∧ Q)) (@instDecidableAnd P Q D F)
      (plus k l) (.op .mul p u) s (max q r) (d+e) := by
  cases D <;> cases F <;> exact bAnd (testBit a) (testBit b)

theorem dOr {P Q : Prop} {D : Decidable P} {F : Decidable Q}
    (a : Paid (.decision P) D k p s q d) (b : Paid (.decision Q) F l u s r e) :
    Paid (.decision (P ∨ Q)) (@instDecidableOr P Q D F)
      (plus k l) (.op .max p u) s (max q r) (d+e) := by
  cases D <;> cases F <;> exact bOr (testBit a) (testBit b)

variable {α : Type w} {P : Prop} {D : Decidable P} {v : Code} {j : Nat}

theorem branch {m : P → Nat} {M : ¬P → Nat} {n : P → Bill} {N : ¬P → Bill}
    (a : Paid (.decision P) D k p s q d) (A : Shape α) (x : P → α) (y : ¬P → α)
    (b : ∀ h, Paid A (x h) l u s (m h) (n h))
    (c : ∀ h, Paid A (y h) j v s (M h) (N h)) :
    Paid A (@dite α P D x y) (plus k (plus l j)) (.branch p u v) s
      (max q (@dite Nat P D m M)) (d+ @dite Bill P D n N) := by
  intro guard
  obtain ⟨z,t,w⟩ := a (Bill.split guard).1
  cases D with
  | isTrue h =>
    have f := (b h).up (plus.left l j) (Nat.le_refl _) (Bill.split guard).2
    obtain ⟨a,g,i⟩ := f
    have eq : z = .int 1 := w
    exact ⟨_,(Runs.yes t (by rw [eq]; decide) g).more time.sum,A.up (plus.right ..) i⟩
  | isFalse h =>
    have f := (c h).up (plus.right l j) (Nat.le_refl _) (Bill.split guard).2
    obtain ⟨a,g,i⟩ := f
    have eq : z = .int 0 := w
    exact ⟨_,(Runs.no t (by rw [eq]; rfl) g).more time.sum,A.up (plus.right ..) i⟩

end Paid
end Diameter.Machine
