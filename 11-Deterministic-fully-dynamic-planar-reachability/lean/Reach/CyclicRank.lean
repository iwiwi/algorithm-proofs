module
public import Reach.ForestCuts
public import Reach.Allocate

@[expose] public section

/-! Integer ranks for one finite orbit. Rank gaps are allowed. Only the first and last ranks depend on where the orbit is opened. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

def Next (k : X → Nat) (x y : X) :=
  (k x < k y ∧ ∀ z, k x < k z → k y ≤ k z) ∨
  ((∀ z, k z ≤ k x) ∧ (∀ z, k y ≤ k z))

structure Linear (f : X → X) (k : X → Nat) : Prop where
  one : ∀ x y, Orbit f x y
  inj : Inject k
  next : ∀ x, Next k x (f x)

variable {l m : List X}

theorem at_cons [DecidableEq X] (h : (l ++ x::m).Nodup) :
    (l ++ x::m).idxOf x = l.length := by
  have d : x ∉ l := fun g => (List.nodup_append.mp h).2.2 _ g _ (.head _) rfl
  rw [List.idxOf_append,ite_eq_right d]; simp

theorem start_zero [DecidableEq X] (t : Ring f a l) : l.idxOf a = 0 := by
  have h := t.line
  cases h with
  | stop => cases t.start
  | go => simp

theorem next_index [DecidableEq X] (t : Ring f a l) (h : x ∈ l) :
    l.idxOf (f x) = l.idxOf x + 1 ∨ l.idxOf x + 1 = l.length ∧ f x = a := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp h
  rw [at_cons t.once]
  obtain ⟨b,u,v⟩ := t.line.breakAt
  cases v with
  | go w =>
    cases q with
    | nil => cases w; simp
    | cons c r =>
      cases w
      left
      have d : ((p ++ [x]) ++ f x::r).Nodup := by simpa using t.once
      simpa using at_cons d

theorem opens [Listed X] (p : Inject f) (h : ∀ x y, Orbit f x y) (a : X) :
    ∃ k, Linear f k ∧ k a = 0 := by
  classical
  obtain ⟨l,r⟩ := exists_ring f p _ all a
  have t (x) := r.mem.mpr (h _ x)
  refine ⟨l.idxOf,⟨h,fun {x y} e => Contours.idx_unique (t x) (t y) e,?_⟩,start_zero r⟩
  intro x
  unfold Next; dsimp only
  rcases next_index r (t x) with e|⟨e,w⟩
  · exact .inl ⟨by omega,fun z q => by omega⟩
  exact .inr ⟨fun z => by have := List.idxOf_lt_length_iff.mpr (t z); omega,
    fun z => by rw [w,start_zero r]; exact Nat.zero_le _⟩

end Reach.Chords
