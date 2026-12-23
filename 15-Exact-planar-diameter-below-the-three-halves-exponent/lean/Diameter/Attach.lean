module

public import Diameter.MSSP

@[expose] public section

/-!
# Inserting a leaf at each selected corner

Split the dart before the indicated corner in its star. This inserts
two consecutive darts on the selected face and leaves every other
face unchanged. The sites need not have distinct underlying vertices.
-/

namespace Diameter.Attach

open Planar.QCircuit Planar.Target Planar.QFace

variable {V D F : Type} {n h f m : Nat} {A : Layout V D} {face : D → F}
  {L : A.Listing face m}

abbrev Dart (D : Type) (m : Nat) := D ⊕ (Fin m × Bool)
abbrev Node (V : Type) (m : Nat) := V ⊕ Fin m

def mark : Node V m → Bool
  | .inl _ => false
  | .inr _ => true

def edge (i : Fin m) : Dart D m := .inr (i,false)
def tip (i : Fin m) : Dart D m := .inr (i,true)

def prior (p : D → Option (Fin m)) (d : D) : Dart D m :=
  match p d with
  | none => .inl d
  | some i => edge i

def Corner (p : D → Option (Fin m)) (g : Fin m → D) :=
  ∀ d i, p d = some i ↔ g i = d

def extend (A : Layout V D) (p : D → Option (Fin m)) (g : Fin m → D) :
    Layout (Node V m) (Dart D m) where
  vertex
    | .inl d => .inl (A.vertex d)
    | .inr (i,false) => .inl (A.vertex (g i))
    | .inr (i,true) => .inr i
  rev
    | .inl d => .inl (A.rev d)
    | .inr (i,b) => .inr (i,!b)
  rot
    | .inl d => prior p (A.rot d)
    | .inr (i,false) => .inl (g i)
    | .inr (i,true) => tip i

def sector (face : D → F) (g : Fin m → D) : Dart D m → F
  | .inl d => face d
  | .inr (i,_) => face (g i)

def origin (g : Fin m → D) : Dart D m → D
  | .inl d => d
  | .inr (i,_) => g i

variable {p : D → Option (Fin m)} {g : Fin m → D}

theorem leaves (A : Layout V D) (p : D → Option (Fin m)) (g : Fin m → D) :
    Multiple.Leaves (extend A p g) mark := by
  constructor
  rintro (d|⟨i,_|_⟩) (e|⟨j,_|_⟩) <;> simp [extend,mark]

theorem origin_prior (ok : Corner p g) (d : D) : origin g (prior p d) = d := by
  unfold prior
  split
  · rfl
  next i eq => exact (ok d i).mp eq

theorem vertex_prior (ok : Corner p g) (A : Layout V D) (d : D) :
    (extend A p g).vertex (prior p d) = .inl (A.vertex d) := by
  unfold prior
  split
  · rfl
  next i eq => simp [edge,extend,(ok d i).mp eq]

theorem sector_prior (ok : Corner p g) (face : D → F) (d : D) :
    sector face g (prior p d) = face d := by
  unfold prior
  split
  · rfl
  next i eq => exact congrArg _ ((ok d i).mp eq)

theorem on_star (ok : Corner p g) (A : Layout V D) (d : D) :
    Along (extend A p g).rot (.inl d) (.inl (A.rot d)) := by
  apply (Along.single (extend A p g).rot (.inl d)).trans
  change Along _ (prior p (A.rot d)) _
  unfold prior
  split
  · exact .refl
  next i eq =>
    have step := Along.single (extend A p g).rot (edge i)
    change Along (extend A p g).rot (edge i) (.inl (g i)) at step
    rwa [(ok _ i).mp eq] at step

theorem on_face (ok : Corner p g) (A : Layout V D) (d : D) :
    Along (extend A p g).next (.inl d) (.inl (A.next d)) := by
  apply (Along.single (extend A p g).next (.inl d)).trans
  change Along _ (prior p (A.next d)) _
  unfold prior
  split
  · exact .refl
  next i eq =>
    have step : Along (extend A p g).next (edge i) (.inl (g i)) := .more (.more .refl)
    rwa [(ok _ i).mp eq] at step

theorem stars (base : A.Valid face) (ok : Corner p g) :
    Orbits (extend A p g).rot (extend A p g).vertex := by
  constructor
  · rintro (v|i)
    · obtain ⟨d,rfl⟩ := base.stars.full v
      exact ⟨.inl d,rfl⟩
    exact ⟨tip i,rfl⟩
  intro d e
  constructor
  · have to_edge (i : Fin m) : Along (extend A p g).rot (.inl (g i)) (edge i) := by
      obtain ⟨u,hu⟩ := base.stars.onto (g i)
      have q := Along.lift Sum.inl (on_star ok A) (base.stars.backward u)
      rw [hu] at q
      have z := q.more
      change Along _ _ (prior p (A.rot u)) at z
      rwa [hu,prior,(ok _ i).mpr rfl] at z
    have both (d e : D) (same : A.vertex d = A.vertex e) :=
      Along.lift Sum.inl (on_star ok A) ((base.stars.iff d e).mp same)
    rcases d with d|⟨i,_|_⟩ <;> rcases e with e|⟨j,_|_⟩ <;>
      simp only [extend,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;> intro eq
    · exact both _ _ eq
    · exact (both _ _ eq).trans (to_edge j)
    · contradiction
    · exact (Along.single (extend A p g).rot (edge i)).trans (both _ _ eq)
    · exact (Along.single (extend A p g).rot (edge i)).trans ((both _ _ eq).trans (to_edge j))
    · contradiction
    · contradiction
    · contradiction
    · subst j; exact .refl
  apply Along.invariant
  rintro (d|⟨i,_|_⟩)
  · change (extend A p g).vertex (prior p (A.rot d)) = .inl (A.vertex d)
    rw [vertex_prior ok,base.stars.fixed]
  · rfl
  · rfl

theorem regions (base : A.Valid face) (ok : Corner p g) :
    Orbits (extend A p g).next (sector face g) := by
  constructor
  · intro v
    obtain ⟨d,rfl⟩ := base.regions.full v
    exact ⟨.inl d,rfl⟩
  intro d e
  constructor
  · intro eq
    have before (d : Dart D m) : Along (extend A p g).next d (.inl (origin g d)) := by
      rcases d with d|⟨i,_|_⟩
      · exact .refl
      · exact .more (.more .refl)
      · exact .more .refl
    have start (i : Fin m) : Along (extend A p g).next (.inl (g i)) (edge i) := by
      obtain ⟨u,hu⟩ := base.regions.onto (g i)
      have q := Along.lift Sum.inl (on_face ok A) (base.regions.backward u)
      rw [hu] at q
      have z := q.more
      change Along _ _ (prior p (A.next u)) at z
      rwa [hu,prior,(ok _ i).mpr rfl] at z
    have after (e : Dart D m) : Along (extend A p g).next (.inl (origin g e)) e := by
      rcases e with e|⟨i,_|_⟩
      · exact .refl
      · exact start i
      · exact (start i).more
    have same (d : Dart D m) : face (origin g d) = sector face g d := by cases d <;> rfl
    exact (before d).trans ((Along.lift Sum.inl (on_face ok A)
      ((base.regions.iff _ _).mp (by rw [same,same,eq]))).trans (after e))
  apply Along.invariant
  rintro (d|⟨i,_|_⟩)
  · change sector face g (prior p (A.next d)) = face d
    rw [sector_prior ok,base.regions.fixed]
  · rfl
  · rfl

theorem link (base : A.Valid face) (p : D → Option (Fin m)) (g : Fin m → D) :
    (extend A p g).Linked := by
  intro P step x y hx
  have orig : ∀ u v, P (.inl u) → P (.inl v) :=
    base.link (fun u => P (.inl u)) (fun d => step (.inl d))
  have all (v : V) : P (.inl v) := by
    rcases x with x|i
    · exact orig _ _ hx
    exact orig _ _ (step (tip i) hx)
  rcases y with y|i
  · exact all y
  exact step (edge i) (all _)

def sphere (S : A.Sphere face n h f) (ok : Corner p g) :
    (extend A p g).Sphere (sector face g) (n+m) (h+m*2) f where
  dual := by
    rintro (d|⟨i,b⟩)
    · exact congrArg Sum.inl (S.dual d)
    · cases b <;> rfl
  different := by
    rintro (d|⟨i,b⟩)
    · exact fun eq => S.different d (Sum.inl.inj eq)
    · cases b <;> simp [extend]
  stars := stars S.toValid ok
  regions := regions S.toValid ok
  link := link S.toValid _ _
  vertices := S.vertices.sum (Index.fin m)
  darts := S.darts.sum ((Index.fin m).times Index.bool)
  faces := S.faces
  euler := by have := S.euler; omega

end Diameter.Attach
