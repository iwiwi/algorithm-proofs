module

public import Interval.LiveLiteral

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

variable {x y z : Point τ} {i j d n : Nat} {l r t : Rope τ}

theorem Page.get (p : Page d t) (x : Point τ) : Mark d (Rope.get x t) := by
  induction p with
  | run h => exact h
  | node _ _ _ _ _ il ir => rw [Rope.get]; split <;> assumption

theorem Page.read (p : Page d t) (x : Point τ) : Response d x (t.read x) := by
  have tag := p.get x
  unfold Rope.read
  cases eq : Rope.get x t with
  | none => exact ⟨Nat.zero_le _,fun _ => rfl,fun h => (Nat.lt_irrefl _ h).elim⟩
  | some v =>
    rw [eq] at tag
    exact Stored.reply tag x

theorem Page.suffix (p : Page d t) (x : Point τ) : Mark d (Rope.fromKey x t) := by
  induction p with
  | run h => exact h
  | node _ _ _ _ b il ir =>
    rw [Rope.fromKey]; split
    · exact il.pick b.sample
    · exact ir

theorem Page.frontPart (p : Page d t) (x : Point τ) : Mark d (Rope.untilKey x t) := by
  induction p with
  | run h => exact h
  | node _ _ _ a _ il ir =>
    rw [Rope.untilKey]; split
    · exact il
    · exact a.sample.pick ir

theorem Page.extract (p : Page d t) (x y : Point τ) : Mark d (Rope.extract x y t) := by
  induction p with
  | run h => exact h
  | node _ _ _ a b il ir =>
    rw [Rope.extract]; split
    · exact il
    split
    · exact (a.suffix _).pick (b.frontPart _)
    · exact ir

theorem Page.seek (p : Page d t) (k : Nat) (low : Side z) (first : Side x) :
    Side (Rope.seek k z t x) := by
  induction p generalizing x with
  | @run v h =>
    cases v
    · rw [Rope.seek]; split <;> assumption
    · exact first
  | node _ _ a _ _ il ir =>
    rw [Rope.seek]
    split
    · exact il first
    · exact ir a

theorem Page.search (p : Page d t) (k : Nat) (low : Side z) :
    Side (t.search k z) := p.seek k low True.intro

theorem Page.front (p : Page d t) : Mark d (Live.front t).1 := by
  induction p with
  | run h => exact h
  | node _ _ _ _ _ il _ => exact il

theorem Page.border (p : Page d t) (dir : Bool) :
    ∀ k, (Live.border dir t).1 = some k → Side k := by
  induction p with
  | run h => simp [Live.border]
  | @node h e s k l r _ _ key _ _ il ir =>
    intro z eq
    simp only [Live.border,Option.some.injEq] at eq
    have aux (u : Rope τ) (ih : ∀ a, (Live.border dir u).1 = some a → Side a) :
        Side ((Live.border dir u).1.getD k) := by
      cases a : (Live.border dir u).1 with
      | none => exact key
      | some v => exact ih v a
    rw [← eq]; split
    · exact aux r ir
    · exact aux l il

end Width
end Interval.Live
