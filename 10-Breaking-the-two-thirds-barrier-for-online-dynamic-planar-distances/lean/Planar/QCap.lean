module
public import Planar.QInverse
public import Planar.QSplice

@[expose] public section

/-! Fill every face of a subdivided map by a ring and a cone.
    For each directed incidence there are three new triangular faces.
    Their indexing does not identify repeated corners on a face. -/
namespace Planar.QCap
open Planar.Target Planar.QCircuit Planar.QSplit

inductive Point (V D F : Type) where
  | old (v : V)
  | ring (d : D)
  | center (i : F)
deriving DecidableEq

inductive Ray (D : Type) where
  | edge (d : D)
  | cross (d : D)
  | out (d : D)
  | leg (d : D)
  | band (d : D)
  | inner (d : D)
  | front (d : D)
  | incline (d : D)
  | spoke (d : D)
deriving DecidableEq

open Point Ray
variable {V D F : Type} {n h f : Nat}

def points (I : Index V n) (J : Index D h) (K : Index F f) :
    Index (Point V D F) (n+(h+f)) :=
  (I.sum (J.sum K)).change
    (fun p => match p with
      | old v => .inl v
      | ring d => .inr (.inl d)
      | center i => .inr (.inr i))
    (fun p => match p with
      | .inl v => old v
      | .inr (.inl d) => ring d
      | .inr (.inr i) => center i)
    (by intro p; cases p <;> rfl)
    (by rintro (v|d|i) <;> rfl)

def rays (J : Index D h) : Index (Ray D) (h*9) :=
  (J.part.part.change
    (fun r => match r with
      | edge d => .start (.start d)
      | cross d => .start (.mid d)
      | out d => .start (.stop d)
      | leg d => .mid (.start d)
      | band d => .mid (.mid d)
      | inner d => .mid (.stop d)
      | front d => .stop (.start d)
      | incline d => .stop (.mid d)
      | spoke d => .stop (.stop d))
    (fun r => match r with
      | .start (.start d) => edge d
      | .start (.mid d) => cross d
      | .start (.stop d) => out d
      | .mid (.start d) => leg d
      | .mid (.mid d) => band d
      | .mid (.stop d) => inner d
      | .stop (.start d) => front d
      | .stop (.mid d) => incline d
      | .stop (.stop d) => spoke d)
    (by intro p; cases p <;> rfl)
    (by rintro (⟨_⟩|⟨_⟩|⟨_⟩) <;> first | rfl | rename_i p; cases p <;> rfl)).cast (by omega)

variable (A : Layout V D) (face : D → F) (pre : D → D)

def vertex : Ray D → Point V D F
  | edge d | cross d | out d => old (A.vertex d)
  | leg d | band d | inner d | front d | incline d => ring d
  | spoke d => center (face d)

def reverse : Ray D → Ray D
  | edge d => edge (A.rev d)
  | cross d => incline (A.rev d)
  | out d => leg d
  | leg d => out d
  | band d => front (pre d)
  | inner d => spoke d
  | front d => band (A.next d)
  | incline d => cross (A.rev d)
  | spoke d => inner d

def turn : Ray D → Ray D
  | edge d => cross d
  | cross d => out (A.rot d)
  | out d => edge d
  | leg d => band d
  | band d => inner d
  | inner d => front d
  | front d => incline d
  | incline d => leg d
  | spoke d => spoke (pre d)

def triangles : Ray D → Part D
  | edge d | leg d => .start d
  | cross d => .start (A.rev d)
  | out d | band d => .mid (pre d)
  | incline d => .mid d
  | front d | spoke d => .stop d
  | inner d => .stop (pre d)

def cap : Layout (Point V D F) (Ray D) :=
  ⟨vertex A face,reverse A pre,turn A pre⟩

def base : Part D → Ray D
  | .start d => out d
  | .mid d => leg d
  | .stop d => spoke d

def anchor : Part D → Ray D
  | .start d => edge d
  | .mid d => incline d
  | .stop d => front d

def stem : Ray D → Part D
  | edge d | cross d | out d => .start d
  | leg d | band d | inner d | front d | incline d => .mid d
  | spoke d => .stop d

variable {A face pre}

theorem edge_orbits (ok : A.Valid face) (inv : Inverse A.next pre) :
    Orbits (turn A pre) (vertex A face) := by
  have down : ∀ p : Ray D, Along (turn A pre) (base (stem p)) p := by
    intro p
    cases p with
    | edge => exact .more .refl
    | cross => exact .more (.more .refl)
    | out | leg | spoke => exact .refl
    | band => exact .more .refl
    | inner => exact .more (.more .refl)
    | front => exact .more (.more (.more .refl))
    | incline => exact .more (.more (.more (.more .refl)))
  have paths (p q : Part D) (eq : vertex A face (base p) = vertex A face (base q)) :
      Along (turn A pre) (base p) (base q) := by
    cases p <;> cases q <;> simp only [base,vertex,Point.old.injEq,Point.ring.injEq,
      Point.center.injEq,reduceCtorEq] at eq <;> try contradiction
    · exact Along.lift Ray.out (fun d => .more (.more (.more .refl))) ((ok.stars.iff _ _).mp eq)
    · rw [eq]; exact .refl
    · exact Along.lift Ray.spoke (fun d => .more .refl) (((inv.reverse ok.regions).iff _ _).mp eq)
  have back : ∀ p : Ray D, Along (turn A pre) p (base (stem p)) := by
    intro p
    cases p with
    | edge d =>
      have a : Along (turn A pre) (edge d) (out (A.rot d)) := .more (.more .refl)
      exact a.trans (paths (.start (A.rot d)) (.start d) (congrArg Point.old (ok.stars.fixed d)))
    | cross d =>
      have a : Along (turn A pre) (cross d) (out (A.rot d)) := .more .refl
      exact a.trans (paths (.start (A.rot d)) (.start d) (congrArg Point.old (ok.stars.fixed d)))
    | out | leg | spoke => exact .refl
    | band => exact .more (.more (.more (.more .refl)))
    | inner => exact .more (.more (.more .refl))
    | front => exact .more (.more .refl)
    | incline => exact .more .refl
  have step : ∀ p, vertex A face (turn A pre p) = vertex A face p := by
    intro p
    cases p <;> simp [vertex,turn,ok.stars.fixed,(inv.reverse ok.regions).fixed]
  refine ⟨?_,fun x y => ⟨?_,Along.invariant step⟩⟩
  · intro v
    cases v with
    | old v =>
      obtain ⟨d,e⟩ := ok.stars.full v
      exact ⟨edge d,congrArg Point.old e⟩
    | ring d => exact ⟨leg d,rfl⟩
    | center i =>
      obtain ⟨d,e⟩ := ok.regions.full i
      exact ⟨spoke d,congrArg Point.center e⟩
  · intro eq
    have conn := paths (stem x) (stem y)
      (((back x).invariant step).symm.trans (eq.trans ((down y).invariant step).symm))
    exact (back x).trans (conn.trans (down y))


theorem three (ok : A.Valid face) (inv : Inverse A.next pre) (x : Ray D) :
    let u := (cap A face pre).next
    u (u (u x)) = x := by
  have l : ∀ d, pre (A.rot (A.rev d)) = d := inv.left
  have r : ∀ d, A.rot (A.rev (pre d)) = d := inv.right
  cases x <;> simp only [cap,Layout.next,reverse,turn,ok.dual,l,r]

theorem triangular (ok : A.Valid face) (inv : Inverse A.next pre) :
    Orbits (cap A face pre).next (triangles A pre) := by
  let u := (cap A face pre).next
  have l : ∀ d, pre (A.rot (A.rev d)) = d := inv.left
  have r : ∀ d, A.rot (A.rev (pre d)) = d := inv.right
  have anchored (p : Part D) : triangles A pre (anchor p) = p := by
    cases p <;> rfl
  have step (p : Ray D) : triangles A pre (u p) = triangles A pre p := by
    cases p <;> simp only [u,cap,Layout.next,reverse,turn,triangles,ok.dual,l]
  have hit (p : Ray D) : let a := anchor (triangles A pre p)
      p = a ∨ p = u a ∨ p = u (u a) := by
    cases p <;> simp [u,anchor,cap,Layout.next,reverse,turn,triangles,ok.dual,
      l,r]
  have loop (p : Ray D) : u (u (u p)) = p := three ok inv _
  have down (p : Ray D) : Along u (anchor (triangles A pre p)) p := by
    rcases hit p with eq|eq|eq
    · exact eq ▸ (show Along u p p from .refl)
    · exact (congrArg (Along u (anchor (triangles A pre p))) eq.symm).mp (.more .refl)
    · exact (congrArg (Along u (anchor (triangles A pre p))) eq.symm).mp (.more (.more .refl))
  have up (p : Ray D) : Along u p (anchor (triangles A pre p)) := by
    generalize hx : anchor (triangles A pre p) = a
    have z := hit p
    dsimp only at z
    rw [hx] at z
    rcases z with rfl|eq|eq
    · exact .refl
    · rw [eq]
      have v := (Along.single u (u a)).more
      rwa [loop] at v
    · rw [eq]
      have v := Along.single u (u (u a))
      rwa [loop] at v
  refine ⟨fun p => ⟨_,anchored p⟩,fun p q => ⟨fun e => ?_,Along.invariant step⟩⟩
  exact (up p).trans (by rw [e]; exact down q)

theorem connected (ok : A.Valid face) (pre : D → D) : (cap A face pre).Linked := by
  intro p h
  have star := ok.link (fun v => p (old v)) (fun d hv => h (edge d) hv)
  have move (v w) (pv : p (old v)) : p w := by
    cases w with
    | old u => exact star v u pv
    | ring d => exact h (out d) (star v (A.vertex d) pv)
    | center i =>
      obtain ⟨d,rfl⟩ := ok.regions.full i
      exact h (inner d) (h (out d) (star v (A.vertex d) pv))
  intro x y hx
  cases x with
  | old v => exact move v y hx
  | ring d => exact move (A.vertex d) y (h (leg d) hx)
  | center i =>
    obtain ⟨d,rfl⟩ := ok.regions.full i
    exact move (A.vertex d) y (h (leg d) (h (spoke d) hx))

theorem valid (ok : A.Valid face) (inv : Inverse A.next pre) :
    (cap A face pre).Valid (triangles A pre) := by
  refine ⟨?_,?_,edge_orbits ok inv,triangular ok inv,connected ok pre⟩
  · intro p
    cases p <;> simp only [cap,reverse,ok.dual,inv.left,inv.right]
  · intro p
    cases p <;> simp [cap,reverse,ok.different]

def sphere (S : A.Sphere face n h f) (inv : Inverse A.next pre) :
    (cap A face pre).Sphere (triangles A pre) (n+(h+f)) (h*9) (h*3) :=
  ⟨valid S.toValid inv,points S.vertices S.darts S.faces,rays S.darts,S.darts.part,
    by have := S.euler; omega⟩

theorem simple (ok : A.Valid face) (inv : Inverse A.next pre)
    (s : A.Simple) (triple : ∀ d, A.next (A.next d) ≠ d) : (cap A face pre).Simple := by
  have origin (d : D) : A.vertex (A.next d) = A.vertex (A.rev d) := ok.stars.fixed _
  have fixed (d : D) : d ≠ A.next d := by
    intro e
    exact s.1 d ((congrArg A.vertex e).trans (origin d))
  have fixed' (d : D) : d ≠ pre d := by
    intro e
    exact fixed d ((inv.right d).symm.trans (congrArg A.next e.symm))
  have rr (a b : D) (e : A.rev a = A.rev b) : a = b := by
    simpa only [ok.dual] using congrArg A.rev e
  have nf (d : D) : pre d ≠ A.next d := by
    intro e
    exact triple d ((congrArg A.next e.symm).trans (inv.right d))
  constructor
  · intro p
    cases p <;> simp [cap,vertex,reverse,s.1,fixed,fixed']
  · intro p q
    cases p <;> cases q <;> simp [cap,vertex,reverse] <;>
      first | exact s.2 _ _ | (have x := s.1; have z := ok.dual; grind)

end Planar.QCap
