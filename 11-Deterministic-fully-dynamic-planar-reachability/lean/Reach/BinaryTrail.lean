module
public import Reach.Sphere

@[expose] public section

/-! A simple path represented by its edge bits. In addition to the
incidence equations keep the exact zero-or-two constraint at every
interior vertex, including those of high degree. -/
namespace Reach.Flux

variable {V E : Type}

def pairOnly (P : PredV E) : Prop :=
  (∀ e, ¬P e) ∨ ∃ a b, a ≠ b ∧ ∀ e, P e ↔ e = a ∨ e = b

def useAt (d : Ends V E) (s : Signal E) (x : V) : PredV E :=
  fun e => s e = true ∧ meets d e x

structure Binary [DecidableEq V] (d : Ends V E) (L : List E) (r u : V)
    (s : Signal E) : Prop where
  balance : Flux.balance d L s = plus (unit r) (unit u)
  used : ∀ e, s e = true → e ∈ L
  interior : ∀ x, x ≠ r → x ≠ u → pairOnly (useAt d s x)
  tip : u ≠ r → ∃ a, ∀ e, useAt d s u e ↔ e = a

variable {d : Ends V E} {L : List E} {s : Signal E}
    {a : E} {r u v x : V} {D : PredV V}

theorem touch_of {e : E} (edge : joins d e u v) (h : meets d e x) : x = u ∨ x = v := by
  unfold meets at h
  rcases edge with t|t <;> rw [t] at h
  · exact h
  · exact h.symm

theorem update_support [DecidableEq E] (unused : s a = false) (e : E) :
    plus s (unit a) e = true ↔ s e = true ∨ e = a := by
  by_cases h : e = a
  · subst e; simp [plus,unit,unused]
  · simp [plus,unit,h]

def within (d : Ends V E) (D : PredV V) (s : Signal E) :=
  ∀ x e, useAt d s x e → D x

variable [DecidableEq V] [DecidableEq E]

theorem Binary.increase (w : Binary d L r u s) (inSet : within d D s)
    (nd : L.Nodup) (m : a ∈ L) (e : joins d a u v)
    (old : D u) (new : ¬D v) :
    Binary d L r v (plus s (unit a)) ∧
    within d (fun x => D x ∨ x = v) (plus s (unit a)) := by
  have empty : s a = false := by
    have miss : ¬s a = true := fun t => new (inSet _ _ ⟨t,(meet_edge e).2⟩)
    simpa using miss
  have neq : u ≠ v := fun h => new (h ▸ old)
  have eq (x f) : useAt d (plus s (unit a)) x f ↔
      useAt d s x f ∨ (f = a ∧ (x = u ∨ x = v)) := by
    rw [useAt,update_support empty]
    constructor
    · rintro ⟨bit,h⟩
      rcases bit with bit|rfl
      · exact .inl ⟨bit,h⟩
      · exact .inr ⟨rfl,touch_of e h⟩
    · rintro (h|⟨rfl,h⟩)
      · exact ⟨.inl h.1,h.2⟩
      · exact ⟨.inr rfl,h.elim (fun t => t.symm ▸ (meet_edge e).1)
          (fun t => t.symm ▸ (meet_edge e).2)⟩
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [sum,w.balance,pulse d nd m,column_pair e,combine]
  · intro f t
    exact ((update_support empty f).mp t).elim (w.used _) (fun k => k.symm ▸ m)
  · intro x n nr
    by_cases q : x = u
    · subst x
      obtain ⟨f,h⟩ := w.tip n
      have diff : f ≠ a := by
        intro k
        have hit := ((h f).mpr rfl).1
        rw [k,empty] at hit
        contradiction
      exact .inr ⟨f,a,diff,fun j => by simp only [eq,h,true_or,and_true]⟩
    · have z : useAt d (plus s (unit a)) x = useAt d s x := by
        funext j; apply propext; simp [eq,q,nr]
      rw [z]
      exact w.interior x n q
  · intro _
    refine ⟨a,?_⟩
    intro f
    have k : ¬useAt d s v f := fun t => new (inSet _ _ t)
    simp [eq,k]
  · intro x f t
    rcases (eq x f).mp t with h|⟨_,rfl|rfl⟩
    · exact .inl (inSet _ _ h)
    · exact .inl old
    · exact .inr rfl

theorem maintained (nd : L.Nodup) (path : Path (whole d L) r u) :
    ∃ D : PredV V, D r ∧ D u ∧ ∀ x, D x → ∃ s, Binary d L r x s ∧ within d D s := by
  induction path with
  | nil =>
    refine ⟨fun x => x = r,rfl,rfl,?_⟩
    rintro _ rfl
    refine ⟨zero,⟨?_,by simp [zero],?_,by simp⟩,by simp [within,useAt,zero]⟩
    · rw [no_flow _ _ zero (fun _ _ => rfl),plus_self]
    · exact fun _ _ _ => .inl (by simp [useAt,zero])
  | @step u v _ e ih =>
    obtain ⟨D,root,t,ok⟩ := ih
    by_cases entered : D v
    · exact ⟨D,root,entered,ok⟩
    obtain ⟨i,m,j⟩ := e
    refine ⟨fun x => D x ∨ x = v,.inl root,.inr rfl,?_⟩
    rintro x (h|rfl)
    · obtain ⟨s,z,p⟩ := ok x h
      exact ⟨s,z,fun b f w => .inl (p b f w)⟩
    · obtain ⟨s,z,p⟩ := ok u t
      exact ⟨_,z.increase p nd m j t entered⟩

theorem simple_path (nd : L.Nodup) (path : Path (whole d L) r u) :
    ∃ s, Binary d L r u s := by
  obtain ⟨_,_,t,ok⟩ := maintained nd path
  obtain ⟨s,g,_⟩ := ok _ t
  exact ⟨s,g⟩

end Reach.Flux
