module

public import Diameter.Discovery

@[expose] public section

/-!
# A characterization of decreasing finishing order

Suppose all members of a set can reach x inside the set. If x
finishes last there, it can reach all the members. This form of the
search lemma avoids maintaining discovery times and a clock.
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

variable {P : V → Prop}

inductive First (P : V → Prop) (x : V) : List V → Prop
  | here {ys : List V} : P x → First P x (x::ys)
  | later {ys : List V} {y : V} : ¬P y → First P x ys → First P x (y::ys)

theorem First.split (h : First P x (ys ++ zs)) :
    First P x ys ∨ ((∀ y ∈ ys, ¬P y) ∧ First P x zs) := by
  induction ys with
  | nil => exact .inr ⟨by simp,h⟩
  | cons y ys ih =>
    rw [List.cons_append] at h
    cases h with
    | here p => exact .inl (.here p)
    | later p q =>
      rcases ih q with a|⟨l,r⟩
      · exact .inl (.later p a)
      exact .inr ⟨by simpa using And.intro p l,r⟩

theorem First.mem (h : First P x ys) : x ∈ ys := by
  induction h with
  | here => simp
  | later _ _ ih => exact List.mem_cons_of_mem _ ih

theorem First.weaken {Q : V → Prop} (h : First P x ys)
    (m : Q x) (le : ∀ x, Q x → P x) : First Q x ys := by
  induction h with
  | here => exact .here m
  | later n _ ih => exact .later (fun t => n (le _ t)) ih

def Attracts (a : V → List V) (P : V → Prop) (x : V) :=
  ∀ C : V → Prop, (∀ u, P u → C u → ∀ v ∈ a u, P v → C v) → ∀ y, P y → C y → C x

def Good (a : V → List V) (ys : List V) :=
  ∀ P : V → Prop, ∀ x, First P x ys → (∀ y, P y → y ∈ ys) →
    Attracts a P x → ∀ v, P v → Reach a x v

theorem tree_closed (l : Trace I a j (put I s x j) (a x) t ys)
    {v : V} (p : v ∈ x::ys) (e : y ∈ a v) (h : color I s y = none) :
    y ∈ x::ys := by
  have seen : color I t y ≠ none := by
    rcases List.mem_cons.mp p with rfl|q
    · exact l.covered e
    exact l.closed q e
  by_cases z : y = x
  · simp [z]
  apply List.mem_cons_of_mem
  exact Classical.byContradiction fun n => seen ((l.old n).trans ((different z).trans h))

theorem tree_fresh (l : Trace I a j (put I s x j) (a x) t ys)
    (r : Trace I a j t xs u zs) (q : y ∈ zs) : y ∉ x::ys := by
  intro p
  apply absurd (r.new q).1
  rcases List.mem_cons.mp p with rfl|p
  · exact l.keep (by rw [self];simp)
  simp [(l.new p).2]

theorem Trace.order (h : Trace I a j s xs t ys) : Good a ys := by
  induction h with
  | nil =>
    intro P x f
    cases f
  | skip _ _ ih => exact ih
  | @start s t u x xs ys zs p l r il ir =>
    intro P v first sub pull
    rcases first.split with head|⟨none,tail⟩
    · apply ir _ _ head _ pull
      intro w mw
      rcases List.mem_append.mp (sub _ mw) with q|q
      · exact q
      apply False.elim
      apply tree_fresh l r head.mem
      apply pull (fun z => z ∈ x::ys) _ w mw q
      intro y _ m z e a
      exact tree_closed l m e ((Trace.start p l r).new (sub z a)).1
    have left (w) (h : P w) : w ∈ x::ys :=
      (List.mem_append.mp (sub _ h)).resolve_left (fun m => none w m h)
    cases tail with
    | here _ =>
      intro w mw
      rcases List.mem_cons.mp (left w mw) with rfl|q
      · exact .id _
      obtain ⟨b,e,d⟩ := l.reaches q
      exact (Reach.edge e).trans d
    | later n g =>
      apply il _ _ g _ pull
      intro w mw
      exact (List.mem_cons.mp (left w mw)).resolve_left (fun e => n (e ▸ mw))

end Diameter.Strong
