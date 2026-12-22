module
public import Reach.PlanarCount

@[expose] public section

/-! Every nonzero dual incidence row in a simple minor has at least three entries. A bipartition excludes exactly three. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

def parity (s : Signal E) : List E → Bool
  | [] => false
  | e::l => s e ^^ parity s l

theorem test [DecidableEq F] (d : Ends F E) (A : List E) (s : Signal E) (y : F) :
    parity s (row d A y) = balance d A s y := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [row,List.filter_cons,hit,balance]
    cases h : column d a y <;> simp [parity,plus,bit,h,←ih,row]

structure Girth (q : Ends I E) (A : List E) (r : Nat) : Prop where
  proper : ∀ e ∈ A, (q e).1 ≠ (q e).2
  same : ∀ a ∈ A, ∀ b ∈ A, joins q b (q a).1 (q a).2 → a = b
  bound : r = 3 ∨ r = 4 ∧ ∃ c, ∀ e ∈ A, delta q c e = true

def Closed [DecidableEq F] (q : Ends I E) (d : Ends F E) (A : List E) :=
  ∀ c, balance d A (delta q c) = zero

theorem separate [DecidableEq I] (u : (q a).1 ≠ (q a).2) (t : (q b).1 ≠ (q b).2)
    (h : ∀ c, delta q c a = delta q c b) : joins q b (q a).1 (q a).2 := by
  have s := h (unit (q a).1)
  have p := h (unit (q a).2)
  simp [unit,delta,u,Ne.symm u] at s p
  unfold joins
  generalize q a = d at *
  generalize q b = e at *
  obtain ⟨x,y⟩ := d
  obtain ⟨i,j⟩ := e
  grind

theorem short [DecidableEq I] (h : Girth q A r) (nd : B.Nodup) (s : B ⊆ A)
    (p : ∀ c, parity (delta q c) B = false) (u : B ≠ []) : r ≤ B.length := by
  match B with
  | [] => exact (u rfl).elim
  | [a] =>
    have n := h.proper a (s (.head _))
    have z := p (unit (q a).1)
    simp [parity,delta,unit,Ne.symm n] at z
  | [a,b] =>
    have l := s (List.mem_cons_self ..)
    have g : b ∈ A := s (.tail _ (.head _))
    have d : a = b := h.same _ l _ g (separate (h.proper a l) (h.proper b g)
      (by intro c; simpa [parity] using p c))
    simp [d] at nd
  | a::b::c::l =>
    rcases h.bound with rfl|⟨rfl,f,m⟩
    · simp
    cases l with
    | cons e l => simp
    | nil =>
      have t := p f
      simp [parity,m a (s (by simp)),m b (s (by simp)),m c (s (by simp))] at t

theorem Closed.girth [DecidableEq I] [DecidableEq F] (c : Closed q d A) (h : Girth q A r)
    (nd : A.Nodup) (x : F) (u : used d A x) : r ≤ (row d A x).length := by
  apply short h (nd.sublist List.filter_sublist) List.filter_sublist.subset
  · intro f
    exact (test d A _ x).trans (congrFun (c f) x)
  obtain ⟨e,m,w⟩ := u
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,w⟩)

end Reach.Planarity
