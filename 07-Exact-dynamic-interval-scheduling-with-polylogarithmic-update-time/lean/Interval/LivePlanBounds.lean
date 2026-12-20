module

public import Interval.LiveCommandBounds

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

inductive Program (d : Nat) : Plan τ → Prop where
  | page {c} : Color d c → Program d (.page c)
  | split {k l r} : Side k → Program d l → Program d r → Program d (.node k l r)

variable {d : Nat} {xs : Commands τ}

theorem ReadyList.first (a : ReadyList d xs) : Side (firstKey xs) := by
  cases xs with
  | nil => trivial
  | cons b bs => exact (a b (List.mem_cons_self ..)).1

theorem ReadyList.gather (a : ReadyList d xs) (n k : Nat) :
    Program d (Live.gather n k xs).plan ∧ ReadyList d (Live.gather n k xs).rest := by
  induction n generalizing k xs with
  | zero => exact ⟨.page True.intro,a⟩
  | succ n ih =>
    rw [Live.gather]
    split
    · cases xs with
      | nil => exact ⟨.page True.intro,a⟩
      | cons c cs =>
        exact ⟨.page (a c (List.mem_cons_self ..)).2,
          fun i m => a i (List.mem_cons_of_mem _ m)⟩
    · obtain ⟨l,b⟩ := ih a (k/2)
      obtain ⟨r,z⟩ := ih b (k-k/2)
      exact ⟨.split b.first l r,z⟩

structure Source (d : Nat) (s : Input τ) : Prop where
  old : Data d s.old
  base : Page d s.base

theorem Page.fresh {base : Rope τ} (p : Page d base) : Source d (newInput base) :=
  ⟨Data.blank ..,p⟩

theorem Source.take {s : Input τ} {cmd : Action τ} (p : Source d s) (a : Color d cmd) :
    Data d (takePage s cmd) := by
  cases cmd with
  | keep => exact p.old
  | clear => exact ⟨.run True.intro,p.base⟩
  | paint => exact ⟨.run a,.run a⟩

end Width
end Interval.Live
