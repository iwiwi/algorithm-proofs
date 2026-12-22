module
public import Planar.SPreparation

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {p q : I → Prop} {d : I → Bool} {x y : I → Nat} {X Y : I → Cell}

def Check (G : Ctx I) (p : I → Prop) := G.Test (fun i => decide (p i))

theorem Test.check (a : G.Test d) (h : ∀ i, d i = true ↔ p i) : G.Check p :=
  a.same (fun i => Bool.eq_iff_iff.mpr (by simpa using h i))

theorem Check.bool (a : G.Check p) : G.Test (fun i => decide (p i)) := a

theorem Check.asFast (a : G.Check p) : G.Fast (fun i => bit (decide (p i))) := a

theorem Check.pull (a : G.Check p) (h : Access G H f) : H.Check (fun j => p (f j)) :=
  a.bool.pull h

theorem Check.use (a : G.Check p) (f : J → I) : (G.use f).Check (fun j => p (f j)) :=
  a.bool.use f

theorem Check.same (a : G.Check p) (h : ∀ i, p i ↔ q i) : G.Check q :=
  (funext (fun i => propext (h i))) ▸ a

theorem Check.const (G : Ctx I) (p : Prop) : G.Check (fun _ => p) :=
  Test.const G (decide p)

theorem Check.neg (a : G.Check p) : G.Check (fun i => ¬p i) :=
  a.bool.neg.check (by simp)

theorem Check.and (a : G.Check p) (b : G.Check q) : G.Check (fun i => p i ∧ q i) :=
  (a.bool.and b.bool).check (by simp)

theorem Check.or (a : G.Check p) (b : G.Check q) : G.Check (fun i => p i ∨ q i) :=
  (a.bool.or b.bool).check (by simp)

theorem Check.imp (a : G.Check p) (b : G.Check q) : G.Check (fun i => p i → q i) :=
  (a.neg.or b).same (by intro i;by_cases t : p i <;> simp [t])

theorem Check.iff (a : G.Check p) (b : G.Check q) : G.Check (fun i => p i ↔ q i) :=
  ((a.imp b).and (b.imp a)).same (fun _ => iff_iff_implies_and_implies.symm)

theorem Check.ne (a : G.Check p) (b : G.Check q) : G.Check (fun i => p i ≠ q i) :=
  (a.iff b).neg.same (by intro i;rw [ne_eq,eq_iff_iff])

theorem Check.eq (a : G.Idx x) (b : G.Idx y) : G.Check (fun i => x i = y i) :=
  (a.eq b).check (by simp)

theorem Check.le (a : G.Idx x) (b : G.Idx y) : G.Check (fun i => x i ≤ y i) :=
  (a.le b).check (by simp)

theorem Check.lt (a : G.Idx x) (b : G.Idx y) : G.Check (fun i => x i < y i) :=
  (a.lt b).check (by simp)

theorem Check.ident {A : I → Type} {e : ∀ i, A i → Nat}
    (u : ∀ i a b, e i a = e i b → a = b) {a b : ∀ i, A i}
    (m : G.Idx (fun i => e i (a i))) (n : G.Idx (fun i => e i (b i))) :
    G.Check (fun i => a i = b i) :=
  (Check.eq m n).same (fun i => ⟨u i _ _,congrArg _⟩)

theorem Check.cond (a : G.Check p) (h : G.Fast X) (k : G.Fast Y) :
    G.Fast (fun i => if p i then X i else Y i) :=
  (Ctx.cond a.bool h k).same (by simp)

theorem Check.choose (a : G.Check p) (h : G.Idx x) (k : G.Idx y) :
    G.Idx (fun i => if p i then x i else y i) :=
  (Idx.choose a.bool h k).same (by simp)

theorem Check.sides (a : G.Check p) (h : (G.on p).Fast (fun i => X i))
    (k : (G.on (fun i => ¬p i)).Fast (fun i => X i)) : G.Fast X :=
  Ctx.sides a.bool (h.use (fun i : {i // decide (p i) = true} => ⟨i.val,of_decide_eq_true i.property⟩))
    (k.use (fun i : {i // decide (p i) = false} => ⟨i.val,of_decide_eq_false i.property⟩))

theorem Check.split (a : G.Check p) (h : (G.on p).Check (fun i => q i))
    (k : (G.on (fun i => ¬p i)).Check (fun i => q i)) : G.Check q :=
  a.sides h k

end Planar.SCPU.Ctx
