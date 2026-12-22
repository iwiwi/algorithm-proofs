module
public import Planar.QStage

@[expose] public section

namespace Planar.QSettle
open Planar.QCircuit
open scoped Classical

variable {V E U : Type} {M : Nat}

/-- Multisource search restricted to an induced set. The seed at each
    vertex can have several equivalent descriptions. Only its minimum
    matters. -/
structure Problem (V E : Type) where
  graph : Graph V E
  cost : E → Nat
  active : V → Prop
  seed : V → Nat → Prop

abbrev Labels (V : Type) := V → Option Nat

variable (P : Problem V E) (s : V) (δ : V → Nat) (r : Labels V)
  {x y z : V} {a c : Nat}

structure Starts : Prop where
  reachable : ∀ x, P.active x → Walk P.graph P.cost s x (δ x)
  zero : P.active s → P.seed s 0
  valid : ∀ x c, P.active x → P.seed x c → δ x ≤ c
  source : δ s = 0
  edge : ∀ e, δ (P.graph.head e) ≤ δ (P.graph.tail e) + P.cost e
  incoming : ∀ e, ¬P.active (P.graph.tail e) → P.active (P.graph.head e) →
    ∃ c ≤ δ (P.graph.tail e) + P.cost e, P.seed (P.graph.head e) c

def pending (x : V) := P.active x ∧ r x = none

def offer (x : V) (c : Nat) :=
  pending P r x ∧ (P.seed x c ∨ ∃ e a, P.graph.head e = x ∧ r (P.graph.tail e) = some a ∧
    a+P.cost e = c)

def Best (z : V × Nat) :=
  offer P r z.1 z.2 ∧ ∀ x a, offer P r x a → z.2 ≤ a

def Sound := ∀ x a, r x = some a → P.active x ∧ δ x = a

noncomputable def insert (x : V) (c : Nat) (v : V) := if v = x then some c else r v

noncomputable def advance :=
  if h : ∃ z, Best P r z then insert r h.choose.1 h.choose.2 else r

noncomputable def run (P : Problem V E) (r : Labels V) : Nat → Labels V
  | 0 => r
  | k+1 => run P (advance P r) k

theorem succ (k : Nat) : run P r (k+1) = run P (advance P r) k := by
  cases k <;> rfl

variable {P s δ r}

theorem Starts.bound (t : Starts P s δ) (h : Sound P δ r) (o : offer P r x c) : δ x ≤ c := by
  rcases o with ⟨p,z|⟨e,a,rfl,u,rfl⟩⟩
  · exact t.valid _ _ p.1 z
  · rw [←(h _ _ u).2]
    exact t.edge _

theorem Starts.cross (t : Starts P s δ) (h : Sound P δ r) {b : Nat}
    (walk : Walk P.graph P.cost x y c)
    (step : δ x ≤ b)
    (atX : P.active x → r x = some (δ x) ∨ ∃ v a, offer P r v a ∧ a ≤ b)
    (finish : pending P r y) : ∃ v a, offer P r v a ∧ a ≤ b+c := by
  induction walk generalizing b with
  | nil x =>
    rcases atX finish.1 with q|q
    · rw [finish.2] at q; contradiction
    · exact q
  | @cons v c e w ih =>
    rw [←Nat.add_assoc]
    apply ih (Nat.le_trans (t.edge e) (Nat.add_le_add_right step _)) _ finish
    intro inside
    cases k : r (P.graph.head e) with
    | some a =>
      left
      -- The value of an already settled vertex is needed at the next step.
      exact congrArg some (h _ _ k).2.symm
    | none =>
      right
      have pend : pending P r (P.graph.head e) := ⟨inside,k⟩
      by_cases e₁ : P.active (P.graph.tail e)
      · rcases atX e₁ with z|⟨v,a,o,l⟩
        · exact ⟨_,_,⟨pend,.inr ⟨e,_,rfl,z,rfl⟩⟩,Nat.add_le_add_right step _⟩
        · exact ⟨_,_,o,Nat.le_trans l (Nat.le_add_right ..)⟩
      · obtain ⟨a,l,o⟩ := t.incoming e e₁ inside
        exact ⟨_,_,⟨pend,.inl o⟩,Nat.le_trans l (Nat.add_le_add_right step _)⟩


theorem Starts.access (t : Starts P s δ) (h : Sound P δ r) (u : pending P r x) :
    ∃ v a, offer P r v a ∧ a ≤ δ x := by
  have start (inside : P.active s) :
      r s = some (δ s) ∨ ∃ v a, offer P r v a ∧ a ≤ 0 := by
    cases k : r s with
    | none => exact .inr ⟨s,0,⟨⟨inside,k⟩,.inl (t.zero inside)⟩,Nat.le_refl _⟩
    | some a => exact .inl (congrArg some (h _ _ k).2.symm)
  simpa only [Nat.zero_add] using
    t.cross h (t.reachable x u.1) (Nat.le_of_eq t.source) start u

theorem Starts.best (t : Starts P s δ) (h : Sound P δ r) (u : pending P r x) :
    ∃ z, Best P r z := by
  obtain ⟨v,a,o,_⟩ := t.access h u
  obtain ⟨c,⟨y,p⟩,l⟩ := least_witness (fun d => ∃ z, offer P r z d)
    (show ∃ z, offer P r z a from ⟨_,o⟩)
  exact ⟨(y,c),p,fun z _ q => l _ ⟨z,q⟩⟩

theorem Starts.sound (t : Starts P s δ) (h : Sound P δ r) : Sound P δ (advance P r) := by
  unfold advance
  split
  · rename_i a
    obtain ⟨q,l⟩ := a.choose_spec
    obtain ⟨_,_,o,u⟩ := t.access h q.1
    have eq := Nat.le_antisymm (t.bound h q) (Nat.le_trans (l _ _ o) u)
    intro x d k
    unfold insert at k
    split at k
    · rename_i e
      subst x
      exact ⟨q.1.1,eq.trans (Option.some.inj k)⟩
    · exact h _ _ k
  · exact h

theorem monotone (P : Problem V E) (r : Labels V) (p : pending P (advance P r) x) :
    pending P r x := by
  obtain ⟨u,q⟩ := p
  refine ⟨u,?_⟩
  unfold advance at q
  split at q
  · unfold insert at q
    split at q
    · contradiction
    · exact q
  · exact q

variable (I : Index U M) (row : U → V)
noncomputable def size (P : Problem V E) (r : Labels V) := I.count (fun u => pending P r (row u))

theorem Starts.progress (t : Starts P s δ) (h : Sound P δ r)
    (all : ∀ x, P.active x → ∃ i, row i = x)
    (p : pending P r x) : size I row P (advance P r) < size I row P r := by
  let a := t.best h p
  obtain ⟨i,e⟩ := all _ a.choose_spec.1.1.1
  have y := a.choose_spec.1.1
  apply I.strict (u:=i) (fun _ => monotone P r)
  · rw [e]
    intro bad
    have z := bad.2
    rw [advance,dite_eq_left a,insert,ite_eq_left rfl] at z
    contradiction
  · rwa [e]

theorem Starts.run_complete (t : Starts P s δ) (h : Sound P δ r)
    (all : ∀ x, P.active x → ∃ i, row i = x)
    {k} (cap : size I row P r ≤ k) :
    Sound P δ (run P r k) ∧ ∀ x, P.active x → run P r k x = some (δ x) := by
  induction k generalizing r with
  | zero =>
    change Sound P δ r ∧ ∀ x, P.active x → r x = some (δ x)
    refine ⟨h,?_⟩
    intro x q
    cases a : r x with
    | none => have := t.progress I row h all (x:=x) ⟨q,a⟩; omega
    | some d => exact congrArg some (h _ _ a).2.symm
  | succ k ih =>
    rw [succ]
    apply ih (t.sound h)
    by_cases p : ∃ x, pending P r x
    · obtain ⟨_,u⟩ := p
      have := t.progress I row h all u
      omega
    · have e : size I row P (advance P r) = 0 :=
        I.zero _ (fun i bad => p ⟨row i,monotone P r bad⟩)
      omega

noncomputable def labels (P : Problem V E) :=
  run P (fun _ => none) (I.count fun i => P.active (row i))

theorem Starts.exact (t : Starts P s δ) (all : ∀ x, P.active x → ∃ i, row i = x)
    (u : P.active x) : labels I row P x = some (δ x) := by
  have h : Sound P δ (fun _ => none) := by intro _ _ q; contradiction
  exact (t.run_complete I row h all (k:=I.count fun i => P.active (row i))
    (I.count_le (fun _ q => q.1))).2 _ u

end Planar.QSettle
