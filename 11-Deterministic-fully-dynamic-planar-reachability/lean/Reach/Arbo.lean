module
public import Reach.Core

@[expose] public section

/-! Directed spanning trees in the contracted dual. Ranks only need to
increase, so they do not have to be updated on a reattached subtree. -/
namespace Reach.Arbo
variable {V : Type} {A : Rel V} {r u v x y : V} {on : PredV V} {d : V → Nat}

structure Tree (A : Rel V) (r : V) (on : PredV V) (d : V → Nat) : Prop where
  root : on r
  zero : d r = 0
  present : ∀ x y, A x y → on x ∧ on y
  strict : ∀ x y, A x y → d x < d y
  unique : ∀ x y z, A x z → A y z → x = y
  spans : ∀ x, on x → Path A r x

theorem Tree.last (t : Tree A r on d) (h : on x) :
    x = r ∨ ∃ p, A p x ∧ ∀ q, A q x → q = p := by
  cases t.spans x h with
  | nil => exact .inl rfl
  | @step a _ _ e => exact .inr ⟨a,e,fun q f => t.unique _ _ _ f e⟩

theorem Tree.pos (t : Tree A r on d) (h : on x) (ne : x ≠ r) : 0 < d x := by
  obtain ⟨p,e,_⟩ := (t.last h).resolve_left ne
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (t.strict p _ e)

variable [DecidableEq V]

def rep (u v x : V) := if x = v then u else x

/-- Merge v into u, dropping just the edge entering v. -/
def contract (A : Rel V) (u v : V) : Rel V :=
  fun x y => y ≠ v ∧ ∃ a, A a y ∧ rep u v a = x

def smaller (on : PredV V) (v : V) : PredV V := fun x => on x ∧ x ≠ v

theorem shallow (rank : d u ≤ d v) (x : V) : d (rep u v x) ≤ d x := by
  unfold rep
  split
  · subst x
    exact rank
  · exact Nat.le_refl _

theorem keep (h : A x y) (ny : y ≠ v) :
    contract A u v (rep u v x) y := ⟨ny,x,h,rfl⟩

theorem Tree.shallow_path (t : Tree A r on d) (h : Path A r x)
    (dx : d x ≤ d v) (ne : x ≠ v) :
    Path (contract A u v) r x := by
  induction h with
  | nil => exact .nil
  | @step a b _ e ih =>
    have da := t.strict _ _ e
    have diff : a ≠ v := by intro eq; rw [eq] at da; omega
    have f : contract A u v a b := ⟨ne,a,e,ite_eq_right diff⟩
    exact (ih (by omega) diff).step f

theorem Tree.transport (t : Tree A r on d) (hu : on u) (ne : u ≠ v)
    (rank : d u ≤ d v) (h : Path A r x) :
    Path (contract A u v) r (rep u v x) := by
  have reach : Path (contract A u v) r u := t.shallow_path (t.spans u hu) rank ne
  induction h with
  | nil =>
    unfold rep
    split
    · exact reach
    · exact .nil
  | @step a b _ e ih =>
    by_cases eq : b = v
    · simpa only [rep, ite_eq_left eq] using reach
    · rw [rep, ite_eq_right eq]
      exact ih.step (keep e eq)

theorem Tree.contract_ok (t : Tree A r on d) (hu : on u) (ne : u ≠ v)
    (rank : d u ≤ d v) : Tree (contract A u v) r (smaller on v) d where
  root := by
    refine ⟨t.root,?_⟩
    intro eq
    have hp := t.pos hu (fun h => ne (h.trans eq))
    rw [←eq,t.zero] at rank
    omega
  zero := t.zero
  present := by
    rintro x y ⟨ny,a,e,rfl⟩
    obtain ⟨ha,hy⟩ := t.present _ _ e
    refine ⟨?_,hy,ny⟩
    unfold rep
    split
    · exact ⟨hu,ne⟩
    · exact ⟨ha,by assumption⟩
  strict := by
    rintro x y ⟨_,a,e,rfl⟩
    exact Nat.lt_of_le_of_lt (shallow rank _) (t.strict _ _ e)
  unique := by
    rintro x y z ⟨_,a,e,rfl⟩ ⟨_,b,f,rfl⟩
    rw [t.unique _ _ _ e f]
  spans := by
    rintro x ⟨hx,nx⟩
    have h := t.transport hu ne rank (t.spans x hx)
    rwa [rep,ite_eq_right nx] at h

theorem one_loss (t : Tree A r on d) (hu : on u) (hv : on v) (ne : u ≠ v)
    (rank : d u ≤ d v) :
    ∃ a, A a v ∧ ∀ x y, A x y →
      ((x = a ∧ y = v) ↔ ¬contract A u v (rep u v x) y) := by
  have nv := (t.contract_ok hu ne rank).root.2.symm
  obtain ⟨a,e,k⟩ := (t.last hv).resolve_left nv
  refine ⟨a,e,?_⟩
  intro x y f
  constructor
  · rintro ⟨_,rfl⟩ h
    exact h.1 rfl
  · intro miss
    by_cases eq : y = v
    · subst y
      exact ⟨k _ f,rfl⟩
    · exact False.elim (miss (keep f eq))

end Reach.Arbo
