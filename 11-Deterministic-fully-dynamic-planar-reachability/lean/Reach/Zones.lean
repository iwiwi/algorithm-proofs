module
public import Reach.TreeMetric

@[expose] public section

/-! Cutting one tree edge splits a connected vertex set into two
connected sets. We keep the actual outgoing edge identifiers. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement Boundary
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a : Signal V} {v w x y : V} {e f : E}

def active (p : Ends V E) (t : PredV E) (a : Signal V) (e : E) :=
  t e ∧ internal p a e = true

def gate (p : Ends V E) (a : Signal V) (f : E) :=
  if a (p f).1 then (p f).1 else (p f).2

structure Zone (p : Ends V E) (t : PredV E) (a : Signal V) (X : List E) : Prop where
  someVertex : ∃ v, a v = true
  span : ∀ x y, a x = true → a y = true → Path (links p (active p t a)) x y
  distinct : X.Nodup
  cuts : ∀ f, f ∈ X ↔ t f ∧ cut p a f

structure Arm (p : Ends V E) (t : PredV E) (a : Signal V) (v w : V) (e : E) : Prop where
  start : a v = true
  stop : a w = true
  tree : t e
  edge : joins p e v w

noncomputable def branch (p : Ends V E) (t : PredV E) (a : Signal V) (e : E) (v : V) :=
  fun x => a x && far p t e v x

noncomputable def fringe (p : Ends V E) (t : PredV E) (a : Signal V) (e : E) (v : V)
    (X : List E) := X.filter (fun f => far p t e v (gate p a f))

theorem top_zone (p : Ends V E) (t : PredV E) (u : Universe U)
    (span : ∀ a b, Path (links p t) a b) : Zone p t ones [] := by
  obtain ⟨v,_⟩ := u.root
  refine ⟨⟨v,rfl⟩,?_,.nil,?_⟩
  · intro x y _ _
    apply (span x y).expand
    rintro _ _ ⟨e,k,j⟩
    exact .edge ⟨e,⟨k,rfl⟩,j⟩
  · intro f; simp [cut,ones]

theorem Zone.gate_on (z : Zone p t a X) (m : f ∈ X) : a (gate p a f) = true := by
  have h := ((z.cuts _).mp m).2
  unfold cut at h
  cases u : a (p f).1 <;> cases s : a (p f).2 <;> simp [gate,u,s] at h ⊢

theorem Zone.sparse (z : Zone p t a X) (small : X.length ≤ 2) : sparse p t a :=
  ⟨X,small,fun f => (z.cuts f).mpr⟩

theorem through (z : Zone p t a X) (m : a v = true) (n : a x = true)
    (ne : v ≠ x) (ac : Acyclic p t) :
    ∃ e w, Arm p t a v w e ∧ far p t e v x = true := by
  have step (y : V) (path : Path (links p (active p t a)) v y) (diff : v ≠ y) :
      ∃ e w, active p t a e ∧ joins p e v w ∧ far p t e v y = true := by
    induction path with
    | nil => contradiction
    | @step u y _ link ih =>
      obtain ⟨f,h,j⟩ := link
      by_cases eq : v = u
      · subst u
        exact ⟨f,y,h,j,by simp [far,differs ac h.1 j]⟩
      obtain ⟨e,w,k,q,l⟩ := ih eq
      have ne : f ≠ e := by
        rintro rfl
        rcases j with g|g <;> rcases q with t|t <;> rw [g] at t <;> simp at t <;> grind
      exact ⟨e,w,k,q,by rw [far,← stays h.1 j ne]; exact l⟩
  obtain ⟨e,w,k,j,q⟩ := step x (z.span _ _ m n) ne
  have r := k.2
  rcases j with h|h <;> simp [internal,h] at r
  · exact ⟨e,w,⟨m,r.2,k.1,.inl h⟩,q⟩
  · exact ⟨e,w,⟨m,r.1,k.1,.inr h⟩,q⟩

end Reach.Centre
