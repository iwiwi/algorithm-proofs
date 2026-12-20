module

public import Interval.BankBill

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

/-- Exactly those vertices visited by the retirement procedure. -/
def cut : Tree τ → Path → Nat
  | .empty,_ => 0
  | t,[] => vertices t
  | .node _ _ l _,true::p => 1+cut l p
  | .node _ _ _ r,false::p => 1+cut r p

theorem all (t : Tree τ) : cut t [] = vertices t := by cases t <;> rfl

theorem le (t : Tree τ) (p : Path) : cut t p ≤ vertices t := by
  induction t generalizing p with
  | empty => simp [cut]
  | node n y l r il ir =>
    match p with
    | [] => exact Nat.le_refl _
    | true::p =>
      have := il p
      rw [cut,vertices]
      omega
    | false::p =>
      have := ir p
      rw [cut,vertices]
      omega

/-- List of exact roots of the unchanged subtrees. The new and old
copies have the same list, even for a replacement at the root. -/
def fringe : Tree τ → Path → List (Tree τ)
  | .empty,_ | _,[] => []
  | .node _ _ l r,true::p => r::fringe l p
  | .node _ _ l r,false::p => l::fringe r p

theorem partition (t : Tree τ) (p : Path) :
    cut t p + ((fringe t p).map vertices).sum = vertices t := by
  induction t generalizing p with
  | empty => simp [cut,fringe,vertices]
  | node n y l r il ir =>
    match p with
    | [] => rfl
    | true::p =>
      have := il p
      simp only [cut,fringe,List.map_cons,List.sum_cons,vertices]
      omega
    | false::p =>
      have := ir p
      simp only [cut,fringe,List.map_cons,List.sum_cons,vertices]
      omega

theorem keeps (x : Token τ) (t : Tree τ) :
    let z := (Eval.inserting x t).value
    fringe t z.2 = fringe z.1.tree z.2 := by
  induction t with
  | empty => rfl
  | node n y l r il ir =>
    simp only [Eval.inserting]
    split <;> split
    · cases (Eval.replaceTree (.node n y l r) x).value.tree <;> rfl
    · simp only [Tree.fork,fringe,il]
    · cases (Eval.replaceTree (.node n y l r) x).value.tree <;> rfl
    · simp only [Tree.fork,fringe,ir]

theorem exchange {t u : Tree τ} {p : Path} (same : fringe t p = fringe u p) :
    cut u p + vertices t = cut t p + vertices u := by
  have l := partition t p
  rw [same] at l
  have r := partition u p
  omega

/-- The end values used by the local ownership checks are obtained
from the very same loop. -/
theorem value_of {a : Port} {q : Req τ a} {u v : Payload τ a}
    {n h m g : Nat} (r : Trip (program τ) (.go q) v n h) (s : Fires q u m g) :
    v = u := by
  obtain ⟨j,k,y,_,_⟩ := s
  have l := r.execute (Nat.le_max_left n j)
  have b := y.execute (Nat.le_max_right n j)
  rw [b] at l
  exact (Config.halt.inj (Reading.mk.inj l).1).symm

end Host
end Engine
end Interval.Live
