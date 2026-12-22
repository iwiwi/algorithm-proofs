module
public import Reach.BinaryTrail
public import Reach.Chart

@[expose] public section

/-! A single path in a small auxiliary graph selects both the long-side
bits of the strips and at most two of the old circles per child. F may
also contain old faces that have no interface at all. -/
namespace Reach.Ribbons
open Flux
variable {I H X F B : Type}

structure Trace (I H X F B : Type) where
  owner : H → I
  hole : X → H
  last : H → X
  face : X → F
  next : X → X
  mate : X → X
  band : Ends X B
  labels : List (Sum B H)
  valid : ∀ h, hole (last h) = h
  circle : ∀ x y, hole x = hole y → Path (fun a b => next a = b) x y
  same : ∀ x, face (mate (next x)) = face x
  strip : ∀ x, mate x = x ∨ ∃ b, joins band b x (mate x)
  linked : ∀ i j, Path (fun k l => ∃ x, owner (hole x) = k ∧ owner (hole (mate x)) = l) i j
  names : Universe labels

variable (g : Trace I H X F B)

def wires : Ends (Sum F I) (Sum B H)
  | .inl b => (.inl (g.face (g.band b).1),.inl (g.face (g.band b).2))
  | .inr h => (.inl (g.face (g.last h)),.inr (g.owner h))

abbrev travel := whole (wires g) g.labels

theorem adjacent (x : X) :
    Path (travel g) (.inl (g.face x)) (.inl (g.face (g.mate x))) := by
  rcases g.strip x with e|⟨b,j⟩
  · rw [e]; exact .nil
  refine .edge ⟨.inl b,g.names.all _,?_⟩
  unfold joins
  rcases j with e|e
  · left; simp [wires,e]
  · right; simp [wires,e]

theorem circle_path (x y : X) (e : g.hole x = g.hole y) :
    Path (travel g) (.inl (g.face x)) (.inl (g.face y)) := by
  have h := g.circle x y e
  clear e
  induction h with
  | nil => exact .nil
  | @step a b _ l ih =>
    change g.next a = b at l
    subst b
    have r := reverse (adjacent g (g.next a))
    rw [g.same] at r
    exact ih.trans r

theorem enter (x : X) :
    Path (travel g) (.inl (g.face x)) (.inr (g.owner (g.hole x))) :=
  (circle_path g x _ (g.valid _).symm).step ⟨.inr (g.hole x),g.names.all _,.inl rfl⟩

theorem children (i j : I) : Path (travel g) (.inr i) (.inr j) := by
  induction g.linked i j with
  | nil => exact .nil
  | step _ e ih =>
    obtain ⟨x,rfl,rfl⟩ := e
    exact ((ih.trans (reverse (enter g x))).trans (adjacent g x)).trans
      (enter g (g.mate x))

theorem between (x y : X) : Path (travel g) (.inl (g.face x)) (.inl (g.face y)) :=
  ((enter g x).trans (children g _ _)).trans (reverse (enter g y))

variable {g}
def Picks (g : Trace I H X F B) (s : Signal (Sum B H)) (i : I) (h : H) :=
  g.owner h = i ∧ s (.inr h) = true

theorem selected {s : Signal (Sum B H)} {i : I} {h : H} :
    useAt (wires g) s (.inr i) (.inr h) ↔ Picks g s i h := by
  simp [useAt,wires,meets,Picks,and_comm,eq_comm (a := i) (b := g.owner h)]

theorem names_of {s : Signal (Sum B H)} {i : I} {b : Sum B H}
    (m : useAt (wires g) s (.inr i) b) : ∃ h, b = .inr h := by
  cases b with
  | inr h => exact ⟨h,rfl⟩
  | inl b => simp [useAt,wires,meets] at m

theorem pair {s : Signal (Sum B H)} {i : I}
    (t : pairOnly (useAt (wires g) s (.inr i))) : pairOnly (Picks g s i) := by
  rcases t with n|⟨a,b,h,k⟩
  · exact .inl (fun _ z => n _ (selected.mpr z))
  obtain ⟨x,rfl⟩ := names_of ((k a).mpr (.inl rfl))
  obtain ⟨y,rfl⟩ := names_of ((k b).mpr (.inr rfl))
  exact .inr ⟨x,y,fun e => h (congrArg _ e),fun z => by
    rw [← selected,k,Sum.inr.injEq,Sum.inr.injEq]⟩

variable [DecidableEq I] [DecidableEq F] {a : Bool → F}

structure Solution (g : Trace I H X F B) (a : Bool → F) (s : Signal (Sum B H)) : Prop where
  picks : ∀ i, pairOnly (Picks g s i)
  even : balance (wires g) g.labels s =
    plus (unit (.inl (a false))) (unit (.inl (a true)))

theorem choose (exposed : ∀ j, ∃ x, g.face x = a j) :
    ∃ s, Solution g a s := by
  classical
  have path : Path (travel g) (.inl (a false)) (.inl (a true)) := by
    obtain ⟨x,h⟩ := exposed false
    obtain ⟨y,k⟩ := exposed true
    rw [← h,← k]
    exact between g x y
  obtain ⟨s,b⟩ := simple_path g.names.unique path
  exact ⟨s,fun i => pair (b.interior (.inr i) (by simp) (by simp)),b.balance⟩

end Reach.Ribbons
