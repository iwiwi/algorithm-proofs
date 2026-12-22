module
public import Reach.ReadLogical

@[expose] public section

/-! Fix the local archives, representatives and component
identifier lookups before either query vertex is given. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}
open Model
variable {X : Graph n} {x y : Fin n}

structure Handle (g : Group n V E) where
  tree : g.c.Tree
  places : g.c.Alloc
  info : g.c.Saved tree places
  rep : g.c.V → g.c.ports

noncomputable def read (t : Handle g) (x y : g.c.V) :=
  let u := fun v => g.c.address t.places (.inl (t.rep v))
  (t.info.info.evaluate (g.c.read t.places) (u x) (u y),
   t.info.info.service (g.c.read t.places) (u x) (u y))

def correct (t : Handle g) (bank : Cache) :=
  bank t.info.info.layout t.info.info.records ∧
  (∀ x, site g.c.f.p (t.rep x) = x) ∧ ∀ x y,
    bound n 1 2 lookupCost 4 (read t x y).2 ∧
    ((read t x y).1 = true ↔ Path g.c.logical x y)

structure Location (G : List (Group n V E)) (x : Fin n) where
  group : Group n V E
  stored : group ∈ G
  localVertex : group.c.V
  same : group.vertex localVertex = x

structure Directory (G : List (Group n V E)) (bank : Cache) where
  table : ∀ g, g ∈ G → Handle g
  valid : ∀ g m, correct (table g m) bank
  find : ∀ x, Option (Location G x)
  missing : ∀ x, find x = none → Location G x → False

theorem Current.directory (now : Current p N U inv z B G old bank pay) :
    Nonempty (Directory G bank) := by
  classical
  obtain ⟨_,_,_,saved⟩ := now.data
  have one (g) (m : g ∈ G) : ∃ t : Handle g, correct t bank := by
    obtain ⟨v,d,l,h,_,active⟩ := saved.get m
    obtain ⟨rep,g',q⟩ := h.1.2.2.2
    exact ⟨⟨v,d,l,rep⟩,active,g',q⟩
  let loc (x) := if h : Nonempty (Location G x) then some (Classical.choice h) else none
  refine ⟨fun g m => (one g m).choose,fun g m => (one g m).choose_spec,loc,?_⟩
  intro x d w
  rw [show loc x = some (Classical.choice (show Nonempty (Location G x) from ⟨w⟩)) from
    dite_eq_left _] at d
  contradiction

namespace Directory
variable (d : Directory G bank)

open Classical in
noncomputable def atPair (a : Location G x) (b : Location G y) : Bool × Nat :=
  if h : b.group = a.group then
    read (d.table a.group a.stored) a.localVertex (h ▸ b.localVertex)
  else (false,0)

noncomputable def ask (x y : Fin n) : Bool × Nat :=
  if x = y then (true,0) else
  match d.find x, d.find y with
  | some a, some b => d.atPair a b
  | _, _ => (false,0)

def right (G : List (Group n V E)) (bank : Cache) (X : Graph n) (x y : Fin n) (r : Bool × Nat) :=
  reply G bank x y r.1 r.2 ∧ bound n 1 2 lookupCost 4 r.2 ∧ (r.1 = true ↔ Path X x y)

omit [DecidableEq V] in
theorem negative (r : Represents X G) (ne : x ≠ y) (q : ¬common G x y) :
    right G bank X x y (false,0) :=
  ⟨.inr (.inl ⟨ne,q,rfl,rfl⟩),Nat.zero_le _,
    ⟨fun e => (Bool.false_ne_true e).elim,fun h => (q (r.different h ne)).elim⟩⟩

omit [DecidableEq V] in
theorem lookup (r : Represents X G) (ne : x ≠ y)
    (a : Location G x) (b : Location G y) :
    right G bank X x y (d.atPair a b) := by
  classical
  obtain ⟨g,m,u,rfl⟩ := a
  obtain ⟨h,t,v,rfl⟩ := b
  by_cases e : h = g
  · subst h
    rw [atPair,dite_eq_left rfl]
    have w := d.valid g m
    have q := w.2.2 u v
    exact ⟨.inr (.inr ⟨g,m,u,v,rfl,rfl,_,_,(d.table g m).info,w.1,_,_,
      w.2.1 _,w.2.1 _,rfl,rfl⟩),q.1,q.2.trans (r.exact_path m _ _)⟩
  rw [atPair,dite_eq_right e]
  apply negative r ne
  rintro ⟨f,v',z,k,p,q⟩
  exact e ((r.apart _ t _ v' _ _ q.symm).trans (r.apart _ v' _ m _ _ p))

omit [DecidableEq V] in
theorem serve (r : Represents X G) (x y : Fin n) :
    right G bank X x y (d.ask x y) := by
  rw [ask]
  split
  · rename_i e
    subst y
    exact ⟨.inl ⟨rfl,rfl,rfl⟩,Nat.zero_le _,⟨fun _ => .nil,fun _ => rfl⟩⟩
  rename_i ne
  cases tx : d.find x with
  | none =>
    apply negative r ne
    rintro ⟨g,m,u,_,h,_⟩
    exact d.missing x tx ⟨g,m,u,h⟩
  | some a =>
    cases ty : d.find y with
    | none =>
      apply negative r ne
      rintro ⟨g,m,_,u,_,h⟩
      exact d.missing y ty ⟨g,m,u,h⟩
    | some b => exact d.lookup r ne a b

end Directory
end Reach.Pairs
