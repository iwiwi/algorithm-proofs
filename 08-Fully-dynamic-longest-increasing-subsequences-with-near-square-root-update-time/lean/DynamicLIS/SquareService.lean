module

public import DynamicLIS.SquareBudget

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

/-- An actual execution from start to first completion. End points
are included in the safety and space clauses. -/
structure Session (n b : Nat) (s : Phase K) (t : Nat) (D : Store K) : Prop where
  path : Journey (limit b) s t (finalize D)
  safe : ∀ i,i≤t → (iterate s i).safe (limit b)
  space : ∀ i,i≤t → (iterate s i).space≤arena n

theorem Journey.session (hj : Journey (limit b) s t (finalize D))
    (hs : Scale n b) (ht : t≤generation b) (h₀ : s.space≤48+6*generation b+n)
    (hr : Real b ws D) : Session n b s t D := by
  refine ⟨hj,?_,?_⟩
  · intro i hi
    by_cases he : i=t
    · rw [he,hj.finish]
      exact hr.safe
    exact (hj.before i (by omega)).2
  intro i hi
  have hv := iterate_space s i
  have ha := hs.capacity
  omega

theorem Scale.preprocess (hs : Scale n b) (hw : ws.length≤n) :
    ∃ D t,t≤initialTicks n ∧ Session n b (.choose n 1 ws) t D ∧ Real b ws D := by
  obtain ⟨D,t,ht,hj,hr⟩ := hs.initialize hw
  have h := Nat.le_trans ht hs.fit.2
  refine ⟨D,t,Nat.le_trans h hs.prep,hj.session hs h ?_ hr,hr⟩
  change 48+ws.length≤_
  omega

theorem Scale.step (hs : Scale n b) (hr : Real b ws D) (he : ed.legal n ws) :
    ∃ E t,t≤editTicks n b ∧ Session n b (.beginEdit D ed) t E ∧ Real b (ed.apply ws) E := by
  obtain ⟨E,t,ht,hj,hf⟩ := hr.advance (edit_mono he hs.covers)
  have h := Nat.le_trans ht hs.fit.1
  refine ⟨E,t,Nat.le_trans ht hs.update,hj.session hs h ?_ hf,hf⟩
  obtain ⟨_,hl,hc⟩ := hr.bounded
  change 48+(2*D.live.heap.used+2*D.shadow.heap.used)≤_
  omega

theorem Session.unique {E : Store K} (h : Session n b s t D)
    (h' : Session n b s u E) : t=u ∧ D=E := by
  have he : t=u := by
    rcases Nat.lt_trichotomy t u with hl|hl|hl
    · have := (h'.path.before t hl).1
      rw [h.path.finish] at this
      cases this
    · exact hl
    have := (h.path.before u hl).1
    rw [h'.path.finish] at this
    cases this
  subst u
  have hh := h.path.finish.symm.trans h'.path.finish
  exact ⟨rfl,(Phase.done.inj hh).1⟩

end DynamicLIS.Square.Dual
