module
public import Planar.QScale

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {a b : A.Tree}
  {w : D → Nat} {δ : V → V → Nat} {x y z : V} {d e : D}

theorem Tree.subset_eq (ok : A.Valid face) (sub : b.Within a.on) (d : D) (h : a.on d) : b.on d := by
  obtain ⟨P,t,u⟩ := a.divider h
  apply Classical.byContradiction
  intro no
  have k : ∀ i, b.on i → (P (A.vertex i) ↔ P (A.End i)) := by
    intro i p
    apply Iff.of_eq
    apply Classical.byContradiction
    intro c
    rcases u i (sub _ p) c with rfl|rfl
    · contradiction
    · exact no ((b.sym d).mpr p)
  exact t (propext (uniform (b.spans ok) k _ _))

theorem Tree.orient (ok : A.Valid face) (a : A.Tree) (z : V) :
    ∃ b : A.Tree, b.root = z ∧ ∀ d, b.on d ↔ a.on d := by
  obtain ⟨b,r,s,_⟩ := bfs ok (a.spans ok) a.sym z
  exact ⟨b,r,fun d => ⟨s _,Tree.subset_eq ok s d⟩⟩

theorem Tree.exit (a : A.Tree) (ne : x ≠ a.root) (on : a.on d)
    (p : a.Under x (A.vertex d)) (q : ¬ a.Under x (A.End d)) : d = a.pick x := by
  rcases (a.separate ne on).mp (fun e => q (Eq.mp e p)) with h|rfl
  · exact h
  · exact False.elim (a.parent_ne ne p)

theorem Tree.up_unique (u : a.Up d) (v : a.Up e) (eq : A.vertex d = A.vertex e) :
    d = e := u.2.symm.trans ((congrArg a.pick eq).trans v.2)

def StepTo (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (z : V) (d : D) :=
  δ (A.vertex d) z = w d + δ (A.End d) z

def Via (δ : V → V → Nat) (z x y : V) := δ x z = δ x y + δ y z

def Uses (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (z : V) (d : D) (x : V) :=
  δ x z = δ x (A.vertex d) + (w d + δ (A.End d) z)

structure Directed (A : Layout V D) (w : D → Nat) (δ : V → V → Nat)
    (z : V) (a : A.Tree) : Prop where
  root : a.root = z
  step : ∀ d, A.StepTo w δ z d ↔ a.Up d

namespace Distances
variable (E : A.Distances w δ)
include E

omit E in
theorem tight_forest (ok : A.Valid face) (c : A.Canonical w) (z : V) :
    ∃ a : A.Tree, a.root = z ∧ ∀ d, A.StepTo w δ z d → a.on d := by
  obtain ⟨t,keep⟩ := c.forest (fun v => δ v z)
  obtain ⟨a,r,p⟩ := t.orient ok z
  refine ⟨a,r,fun d e => (p d).mpr (keep _ ?_)⟩
  unfold StepTo at e
  unfold Tight grad
  dsimp only
  omega

theorem directed (ok : A.Valid face) (c : A.Canonical w) (z : V) :
    ∃ a, A.Directed w δ z a := by
  obtain ⟨a,r,on⟩ := tight_forest (δ:=δ) ok c z
  have rise (x : V) (ne : x ≠ a.root) : A.StepTo w δ z (a.pick x) := by
    apply Classical.byContradiction
    intro no
    have h : ∀ d, A.StepTo w δ z d → a.Under x (A.vertex d) → a.Under x (A.End d) := by
      intro d p s
      apply Classical.byContradiction
      intro t
      exact no ((a.exit ne (on _ p) s t) ▸ p)
    have t := (E.path (P:=a.Under x) (z:=z) h Tree.Under.self).2.1
    have l := t.lt (by rwa [←r])
    rw [←r,a.zero] at l
    omega
  have up (d) (p : a.Up d) : A.StepTo w δ z d := by
    have h := rise _ p.1
    rwa [p.2] at h
  refine ⟨a,r,fun d => ⟨fun p => ?_,up d⟩⟩
  rcases on d p with h|h
  · exact h
  · have t := up _ h
    have pos := c.positive d
    unfold StepTo at p t
    rw [End,ok.dual] at t
    unfold End at p
    omega

theorem via_step (p : Via δ z (A.vertex d) y) (q : A.StepTo w δ y d) :
    A.StepTo w δ z d ∧ Via δ z (A.End d) y := by
  have l := E.triangle (A.End d) y z
  have r := E.forward d z
  unfold Via at p ⊢
  unfold StepTo at q ⊢
  omega

theorem uses (x z : V) (d : D) :
    A.Uses w δ z d x ↔ A.StepTo w δ z d ∧ Via δ z x (A.vertex d) := by
  have e := E.forward d z
  have t := E.triangle x (A.vertex d) z
  unfold Uses StepTo Via
  omega

theorem via_iff (dir : A.Directed w δ z a) (x y : V) :
    Via δ z x y ↔ a.Under y x := by
  constructor
  · intro p
    let P t := Via δ z t y ∧ a.Under t x
    have step : ∀ d, A.StepTo w δ y d → P (A.vertex d) → P (A.End d) := by
      rintro d h ⟨u,v⟩
      obtain ⟨r,l⟩ := E.via_step u h
      have f := (dir.step _).mp r
      have same : a.parent (A.vertex d) = A.End d := by rw [Tree.parent,f.2]
      exact ⟨l,(Tree.Under.child _ f.1 (same.symm ▸ Tree.Under.self)).trans v⟩
    exact (E.path (z:=y) (P:=P) step ⟨p,.self⟩).2.1.2
  · intro p
    induction p with
    | self => simp [Via,E.zero]
    | child v nv p ih =>
      have h := (dir.step _).mpr (a.up_pick nv)
      have t := E.forward (a.pick v) y
      have l := E.triangle v y z
      unfold StepTo at h
      rw [a.origin] at h t
      unfold Via at *
      unfold Tree.parent at ih
      omega

theorem uses_iff (dir : A.Directed w δ z a) (x : V) (d : D) :
    A.Uses w δ z d x ↔ a.Up d ∧ a.Under (A.vertex d) x := by
  rw [E.uses,dir.step,E.via_iff dir]

theorem first (c : A.Canonical w) (ok : A.Valid face) (p : A.StepTo w δ z d)
    (q : A.StepTo w δ z e) (same : A.vertex d = A.vertex e) : d = e := by
  obtain ⟨a,h⟩ := E.directed ok c z
  exact Tree.up_unique ((h.step _).mp p) ((h.step _).mp q) same

end Distances
end Planar.QCircuit.Layout
