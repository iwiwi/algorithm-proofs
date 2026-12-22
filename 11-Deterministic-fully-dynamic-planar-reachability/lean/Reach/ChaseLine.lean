module
public import Reach.SocketRun

@[expose] public section

/-! A uniform pointer chase with a specified first stopping point. The witness is used only in the termination proof. -/
namespace Reach.Chase
open Tape Alg Word
variable {X Y I J K : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {f : Nat → Nat} {x y z i j k n : Nat} {L R : List Nat}

abbrev Until (f : Nat → Nat) (x y : Nat) (l : List Nat) :=
  Tape.First f (fun i => i = y) x y l

noncomputable def follow (f : Nat → Nat) (x y : Nat) : List Nat :=
  open Classical in
    if h : ∃ L, Until f x y L then Classical.choose h else []

theorem follows (h : Until f x y L) : follow f x y = L := by
  have w : ∃ L, Until f x y L := ⟨_,h⟩
  rw [follow,dite_eq_left w]
  exact ((Classical.choose_spec w).unique h).2

abbrev Loc := Nat × List Nat
def invariant (f : Nat → Nat) (y : Nat) (l : List Nat) (q : Loc) :=
  ∃ r, Until f q.1 y r ∧ q.2.reverse ++ r = l
def go (f : Nat → Nat) (q : Loc) := (f q.1,q.1::q.2)
def check (y : Nat) (q : Loc) := !(decide (q.1 = y))
def left (l : List Nat) (q : Loc) := l.length - q.2.length

variable {q : Loc}

theorem move (g : invariant f y L q) (z : check y q = true) :
    invariant f y L (go f q) ∧ left L (go f q) < left L q := by
  obtain ⟨r,h,e⟩ := g
  cases r with
  | nil =>
    have y := nil_line h.walk
    simp [check,y] at z
  | cons v r =>
    obtain ⟨b,a⟩ := step_line h.walk
    subst v
    refine ⟨⟨r,⟨a,rfl,fun _ m => h.openRun _ (.tail _ m)⟩,?_⟩,?_⟩
    · simpa [go] using e
    simp [left,go,←e]; omega

theorem done (g : invariant f y L q) (z : check y q = false) : q.2 = L.reverse := by
  obtain ⟨r,h,e⟩ := g
  have k : q.1 = y := by simpa [check] using z
  have u : r = [] := by
    apply Classical.byContradiction
    intro m
    exact h.openRun _ (h.walk.start m) k
  rw [u,List.append_nil] at e
  simp [←e]

theorem in_list (g : invariant f y L q) : q.1 ∈ y::L ∧ q.2 ⊆ L := by
  obtain ⟨r,h,rfl⟩ := g
  refine ⟨?_,fun _ m => List.mem_append_left _ (List.mem_reverse.mpr m)⟩
  by_cases e : r = []
  · rw [e] at h
    exact List.mem_cons.mpr (.inl (nil_line h.walk))
  exact .tail _ (List.mem_append_right _ (h.walk.start e))

end Reach.Chase
