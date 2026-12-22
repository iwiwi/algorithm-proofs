module
public import Reach.Indexed

@[expose] public section

/-! Forest operations on arbitrary edge labels. Spanning means that
every listed pair is connected, even when the support is disconnected. -/
namespace Reach.Patch
open Flux Decrement
variable {V E : Type} {p : Ends V E} {T S G H : PredV E} {x y : V} {e f : E}

def linked (p : Ends V E) (T : PredV E) (e : E) :=
  Path (links p T) (p e).1 (p e).2
def spans (p : Ends V E) (T G : PredV E) :=
  ∀ e, G e → linked p T e
def sub (T G : PredV E) := ∀ e, T e → G e

theorem linked.route (h : linked p T e) (j : joins p e x y) : Path (links p T) x y := by
  unfold linked at h
  rcases j with q|q <;> rw [q] at h
  · exact h
  · exact reverse h

theorem spans.map (h : spans p S T) (q : Path (links p T) x y) : Path (links p S) x y := by
  apply q.expand
  rintro a b ⟨e,m,k⟩
  exact (h e m).route k

theorem spans.trans (h : spans p S T) (q : spans p T G) : spans p S G :=
  fun e m => h.map (q e m)

theorem sub.spans (h : sub T G) (p : Ends V E) : spans p G T :=
  fun e m => .edge ⟨e,h _ m,.inl rfl⟩

theorem sub.path (h : sub T G) (q : Path (links p T) x y) : Path (links p G) x y :=
  (h.spans p).map q

theorem sub.trans (a : sub S T) (b : sub T G) : sub S G := fun e m => b e (a e m)

theorem sub.acyclic (h : sub T G) (a : Acyclic p G) : Acyclic p T := by
  intro e m r
  have inc : sub (Free.remove T e) (Free.remove G e) := fun f t => ⟨h f t.1,t.2⟩
  exact a e (h e m) (inc.path r)

theorem contains (u : T e) : linked p T e := .edge ⟨e,u,.inl rfl⟩

theorem lift_add (T : PredV E) (e : E) : sub T (Free.insert T e) :=
  fun _ m => .inl m
theorem drop_sub (T : PredV E) (e : E) : sub (Free.remove T e) T :=
  fun _ m => m.1

/-- If a path breaks on removing e, the two resulting endpoints
lie on opposite sides of its cut, witnessed by paths avoiding e. -/
theorem disconnected (q : Path (links p T) x y)
    (off : ¬ Path (links p (Free.remove T e)) x y) :
    ∃ a b, T e ∧ joins p e a b ∧
      Path (links p (Free.remove T e)) x a ∧ Path (links p (Free.remove T e)) b y := by
  induction q with
  | nil => exact False.elim (off .nil)
  | @step u v _ s ih =>
    obtain ⟨f,m,j⟩ := s
    by_cases eq : f = e
    · subst f
      by_cases ok : Path (links p (Free.remove T e)) x u
      · exact ⟨u,v,m,j,ok,.nil⟩
      obtain ⟨a,b,n,k,l,r⟩ := ih ok
      have z : a = u ∧ b = v ∨ a = v ∧ b = u := by
        rcases j with j|j <;> rcases k with k|k <;> rw [j] at k <;> simp at k <;> grind
      rcases z with ⟨rfl,_⟩|⟨rfl,_⟩
      · contradiction
      · contradiction
    · have edge : links p (Free.remove T e) u v := ⟨_,⟨m,eq⟩,j⟩
      obtain ⟨a,b,n,k,l,r⟩ := ih (fun h => off (h.step edge))
      exact ⟨a,b,n,k,l,r.step edge⟩

theorem recover (before : linked p T f) (off : ¬linked p (Free.remove T e) f)
    (keep : sub (Free.remove T e) S) (replace : linked p S f) :
    T e ∧ spans p S T := by
  obtain ⟨a,b,m,j,l,r⟩ := disconnected before off
  have path : Path (links p S) a b :=
    (reverse (keep.path l)).trans (replace.trans (reverse (keep.path r)))
  refine ⟨m,fun g h => ?_⟩
  by_cases eq : g = e
  · subst g
    unfold linked
    rcases j with u|u <;> rw [u]
    · exact path
    · exact reverse path
  · exact contains (keep _ ⟨h,eq⟩)

theorem acyclic_add (a : Acyclic p T) (off : ¬linked p T f) : Acyclic p (Free.insert T f) := by
  intro e m path
  by_cases eq : e = f
  · subst e
    have z : sub (Free.remove (Free.insert T f) f) T := fun _ q => q.1.resolve_right q.2
    exact off (z.path path)
  have te := m.resolve_right eq
  have sub' : sub (Free.remove (Free.insert T f) e) (Free.insert (Free.remove T e) f) :=
    fun x h => h.1.elim (fun k => .inl ⟨k,h.2⟩) Or.inr
  have p' := sub'.path path
  have bad : ¬linked p (Free.remove (Free.insert (Free.remove T e) f) f) e := by
    have less : sub (Free.remove (Free.insert (Free.remove T e) f) f) (Free.remove T e) :=
      fun _ q => q.1.resolve_right q.2
    exact fun r => a e te (less.path r)
  have keep : sub (Free.remove (Free.insert (Free.remove T e) f) f) T :=
    fun _ q => (q.1.resolve_right q.2).1
  have r := recover p' bad keep (contains te)
  exact off (r.2 _ (.inr rfl))

end Reach.Patch
