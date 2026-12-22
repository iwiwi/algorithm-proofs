module
public import Reach.FamilyMove

@[expose] public section

/-! Lookup at original vertices, with loops and isolated labels.
The one-component search need not go through the global forest. -/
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

def common (G : List (Group n V E)) (x y : Fin n) :=
  ∃ g, g ∈ G ∧ ∃ u v, g.vertex u = x ∧ g.vertex v = y

structure Represents (X : Graph n) (G : List (Group n V E)) : Prop where
  inject : ∀ g, g ∈ G → Inject g.vertex
  apart : ∀ g, g ∈ G → ∀ h, h ∈ G → ∀ u v, g.vertex u = h.vertex v → g = h
  sound : ∀ g, g ∈ G → ∀ u v, g.c.logical u v → X (g.vertex u) (g.vertex v)
  all : ∀ x y, x ≠ y → X x y → ∃ g, g ∈ G ∧ ∃ u v, g.vertex u = x ∧ g.vertex v = y ∧
    g.c.logical u v

namespace Represents
variable (r : Represents X G)
include r

omit [DecidableEq V] in
theorem different (t : Path X x y) (ne : x ≠ y) : common G x y := by
  induction t with
  | nil => exact (ne rfl).elim
  | @step u v _ e ih =>
    by_cases b : u = v
    · subst v; exact ih ne
    obtain ⟨g,m,i,j,k,z,_⟩ := r.all _ _ b e
    by_cases f : x = u
    · exact ⟨_,m,_,_,k.trans f.symm,z⟩
    obtain ⟨h,t,a,d,l,q⟩ := ih f
    obtain rfl := r.apart h t g m _ _ (q.trans k.symm)
    exact ⟨_,t,_,_,l,z⟩

omit [DecidableEq V] in
theorem within_group (m : g ∈ G) {a} (t : Path X (g.vertex a) x) :
    ∃ b, g.vertex b = x ∧ Path g.c.logical a b := by
  induction t with
  | nil => exact ⟨_,rfl,.nil⟩
  | @step u v _ e ih =>
    obtain ⟨c,rfl,q⟩ := ih
    by_cases b : g.vertex c = v
    · exact ⟨_,b,q⟩
    obtain ⟨h,t,i,j,k,z,w⟩ := r.all _ _ b e
    obtain rfl := r.apart g m h t _ _ k.symm
    obtain rfl := r.inject _ t k
    exact ⟨_,z,q.step w⟩

omit [DecidableEq V] in
theorem exact_path (m : g ∈ G) (a b) :
    Path g.c.logical a b ↔ Path X (g.vertex a) (g.vertex b) := by
  constructor
  · intro t
    exact t.map _ (fun x y h => .edge (r.sound _ m x y h))
  intro t
  obtain ⟨v,q,f⟩ := r.within_group m t
  exact r.inject _ m q ▸ f

end Represents

def lookupCost := 2*speed 31*4^4*6

def readGroup (G : List (Group n V E)) (bank : Cache) (x y : Fin n)
    (bit : Bool) (inner : Nat) :=
  ∃ g, g ∈ G ∧ ∃ u v, g.vertex u = x ∧ g.vertex v = y ∧
    ∃ t d, ∃ l : g.c.Saved t d, bank l.info.layout l.info.records ∧
      ∃ a b, site g.c.f.p a = u ∧ site g.c.f.p b = v ∧
        let i := g.c.address d (.inl a)
        let j := g.c.address d (.inl b)
        bit = l.info.evaluate (g.c.read d) i j ∧ inner = l.info.service (g.c.read d) i j

def reply (G : List (Group n V E)) (bank : Cache) (x y : Fin n) (bit : Bool) (inner : Nat) :=
  (x = y ∧ bit = true ∧ inner = 0) ∨
  (x ≠ y ∧ ¬common G x y ∧ bit = false ∧ inner = 0) ∨ readGroup G bank x y bit inner

theorem Current.query (now : Current p N U inv z B G old bank pay) (r : Represents X G) (x y) :
    ∃ bit inner, reply G bank x y bit inner ∧ bound n 1 2 lookupCost 4 inner ∧
      (bit = true ↔ Path X x y) := by
  by_cases ne : x = y
  · subst y
    exact ⟨_,_,.inl ⟨rfl,rfl,rfl⟩,Nat.zero_le _,⟨fun _ => .nil,fun _ => rfl⟩⟩
  by_cases t : common G x y
  · obtain ⟨g,m,i,j,rfl,rfl⟩ := t
    obtain ⟨_,_,_,saved⟩ := now.data
    obtain ⟨v,d,l,h,_,active⟩ := saved.get m
    obtain ⟨rep,g',q⟩ := h.1.2.2.2
    have a := q i j
    exact ⟨_,_,.inr (.inr ⟨_,m,_,_,rfl,rfl,_,_,l,active,_,_,g' _,g' _,rfl,rfl⟩),
      a.1,a.2.trans (r.exact_path m i j)⟩
  exact ⟨_,_,.inr (.inl ⟨ne,t,rfl,rfl⟩),Nat.zero_le _,
    ⟨fun q => (Bool.false_ne_true q).elim,fun q => (t (r.different q ne)).elim⟩⟩

end Reach.Pairs
