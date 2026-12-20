module

public import Interval.LiveLocatorBounds

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

def Color (d : Nat) : Action τ → Prop
  | .paint v => Stored d v
  | _ => True

def ResultOf (d : Nat) : Choice τ → Prop
  | .use c => Color d c
  | .cut k => Side k

def Tests (d : Nat) (f : DecideAt τ) := ∀ a b, ResultOf d (f a b)

variable {u v : Face τ} {l r t : Rope τ} {x y z : Point τ} {i j d : Nat}

theorem View.both (p : View i u) (q : View j v) (k n : Nat) (a : Side z) :
    Side (lift u.seek v.seek k n z) := p.seek _ (q.seek _ a)

theorem View.join (p : View i u) (q : View j v) :
    Tests (i+j) (joinTest u v) := by
  intro a b
  simp only [joinTest]
  split
  · exact p.seek _ True.intro
  split
  · exact p.both q _ _ True.intro
  split
  · trivial
  next large =>
    split
    · trivial
    next k e =>
      split
      · exact ((p.read a).add (q.read _)).use (by omega)
      · exact p.both q _ _ ((p.probe q _ _ e).cross _)

theorem Tests.edit {test : DecideAt τ} (p : Tests d test)
    (prior : Page d t) (h : Center y) :
    Tests d (updateTest t y test) := by
  intro a b
  simp only [updateTest]
  split
  · trivial
  split
  · exact prior.search _ True.intro
  split
  · exact prior.search _ True.intro
  split
  · split
    · exact p a b
    · exact prior.search _ (h.cross _)
  · trivial

def ReadyList (d : Nat) (s : Commands τ) :=
  ∀ b ∈ s, Side b.1 ∧ Color d b.2

variable {xs : Commands τ}

theorem ReadyList.nil (d : Nat) : ReadyList d ([] : Commands τ) := by simp [ReadyList]

theorem ReadyList.cons {c : Action τ} (a : ReadyList d xs) (k : Side x) (h : Color d c) :
    ReadyList d ((x,c)::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨k,h⟩
  · exact a y hy

theorem Tests.emit {test : DecideAt τ} (p : Tests d test) (tick : Tick.Price τ)
    (n : Nat) (a : Side x) (y : Point τ) (r : ReadyList d xs) :
    ReadyList d (Live.emit test tick n x y xs).actions := by
  induction n generalizing x y xs with
  | zero => exact r
  | succ n ih =>
    have e := p x y
    rw [Live.emit]
    cases h : test x y with
    | use c => rw [h] at e; exact r.cons a e
    | cut k =>
      rw [h] at e
      exact ih a _ (ih e y r)

theorem Page.send (p : Page d t) (k : Side x) (r : ReadyList d xs) :
    ReadyList d (Live.send x t xs).actions := by
  induction p generalizing x xs with
  | @run tag a =>
    apply r.cons k
    cases tag
    · trivial
    · exact a
  | @node _ _ _ cut _ _ _ _ a _ _ il ir =>
    exact il k (ir a r)

end Width
end Interval.Live
