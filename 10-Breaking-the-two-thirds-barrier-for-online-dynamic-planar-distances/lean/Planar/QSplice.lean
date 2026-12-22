module
public import Planar.QCircuit

@[expose] public section

/-! Subdivision on directed incidences. A peg is indexed by the
    original dart starting at its nearer endpoint. Traversing from either
    side visits both pegs in opposite order. -/
namespace Planar.QCircuit
open Planar.Target Planar.QSplit

variable {D V F : Type} {n h f : Nat}

def Index.part (I : Index D h) : Index (Part D) (h*3) :=
  ((I.sum (I.sum I)).change
    (fun p => match p with
      | Part.start d => .inl d
      | .mid d => .inr (.inl d)
      | .stop d => .inr (.inr d))
    (fun p => match p with
      | .inl d => Part.start d
      | .inr (.inl d) => .mid d
      | .inr (.inr d) => .stop d)
    (by intro p; cases p <;> rfl)
    (by rintro (d|d|d) <;> rfl)).cast (by omega)

namespace Layout

def split (A : Layout V D) : Layout (V ⊕ D) (Part D) where
  vertex
    | .start d => .inl (A.vertex d)
    | .mid d => .inr d
    | .stop d => .inr (A.rev d)
  rev
    | .start d => .stop (A.rev d)
    | .mid d => .mid (A.rev d)
    | .stop d => .start (A.rev d)
  rot
    | .start d => .start (A.rot d)
    | .mid d => .stop (A.rev d)
    | .stop d => .mid (A.rev d)

variable {A : Layout V D} {label : D → F}

theorem valid_split (ok : A.Valid label) : A.split.Valid (label ∘ Part.ribbon) := by
  have first (d : D) : A.split.next (.start d) = .mid d := by
    simp [next,split,ok.dual]
  have second (d : D) : A.split.next (.mid d) = .stop d := by
    simp [next,split,ok.dual]
  have third (d : D) : A.split.next (.stop d) = .start (A.next d) := rfl
  have walkStar (d e : D) (eq : A.vertex d = A.vertex e) :
      Along A.split.rot (.start d) (.start e) :=
    Along.lift Part.start (fun _ => .more .refl) ((ok.stars.iff _ _).mp eq)
  have around : ∀ p : Part D, A.split.vertex (A.split.rot p) = A.split.vertex p := by
    intro p
    cases p <;> simp [split,ok.dual,ok.stars.fixed]
  have walkFace (d e : D) (eq : label d = label e) :
      Along A.split.next (.start d) (.start e) := by
    apply Along.lift Part.start _ ((ok.regions.iff _ _).mp eq)
    intro x
    have a := Along.single A.split.next (.start x)
    have b := (a.more).more
    rw [first,second,third] at b
    exact b
  have onward (p : Part D) :
      Along A.split.next p (.start (A.next p.ribbon)) := by
    cases p with
    | start d =>
      exact walkFace d _ (ok.regions.fixed d).symm
    | mid d =>
      have a := (Along.single A.split.next (.mid d)).more
      rw [second,third] at a
      exact a
    | stop d => exact .more .refl
  have reach (p : Part D) : Along A.split.next (.start p.ribbon) p := by
    cases p with
    | start => exact .refl
    | mid d =>
      have h := Along.single A.split.next (.start d)
      rw [first] at h
      exact h
    | stop d =>
      have a := (Along.single A.split.next (.start d)).more
      rw [first,second] at a
      exact a
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro p
    cases p <;> simp [split,ok.dual]
  · intro p
    cases p <;> simp [split,ok.different]
  · rintro (v|d)
    · obtain ⟨e,he⟩ := ok.stars.full v
      exact ⟨.start e,congrArg Sum.inl he⟩
    · exact ⟨.mid d,rfl⟩
  · intro x y
    refine ⟨?_,Along.invariant around⟩
    cases x <;> cases y <;> simp only [split,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,false_implies]
    · exact fun h => walkStar _ _ h
    · rintro rfl; exact .refl
    · rintro rfl
      change Along A.split.rot _ _
      rename_i d
      have h := Along.single A.split.rot (.mid (A.rev d))
      simpa [split,ok.dual] using h
    · rintro rfl; exact .more .refl
    · intro e
      have eq := congrArg A.rev e
      simp only [ok.dual] at eq
      subst_vars
      exact .refl
  · intro i
    obtain ⟨d,eq⟩ := ok.regions.full i
    exact ⟨.start d,eq⟩
  · intro x y
    constructor
    · intro e
      have q : label (A.next x.ribbon) = label y.ribbon :=
        (ok.regions.fixed _).trans e
      exact (onward x).trans ((walkFace _ _ q).trans (reach y))
    · apply Along.invariant
      intro p
      cases p <;> simp [first,second,third,Part.ribbon,ok.regions.fixed]
  · intro p step
    have one (d : D) : p (.inl (A.vertex d)) → p (.inr d) := by
      simpa [split,ok.dual] using step (.start d)
    have two (d : D) : p (.inr d) → p (.inr (A.rev d)) := step (.mid d)
    have three (d : D) : p (.inr (A.rev d)) → p (.inl (A.vertex (A.rev d))) := step (.stop d)
    have all := ok.link (fun v => p (.inl v)) (fun d hv => three d (two d (one d hv)))
    rintro (x|x) (y|y) px
    · exact all x y px
    · exact one y (all x _ px)
    · exact all _ y (three x (two x px))
    · exact one y (all _ _ (three x (two x px)))

def sphere_split (S : A.Sphere label n h f) :
    A.split.Sphere (label ∘ Part.ribbon) (n+h) (h*3) f :=
  ⟨valid_split S.toValid,S.vertices.sum S.darts,S.darts.part,S.faces,
    by have := S.euler; omega⟩

theorem split_simple (ok : A.Valid label) : A.split.Simple := by
  constructor
  · intro p
    cases p <;> simp [split,ok.dual,Ne.symm (ok.different _)]
  · intro p q
    cases p <;> cases q <;> simp [split,ok.dual]
    · exact fun e _ => e
    · intro h _
      simpa only [ok.dual] using congrArg A.rev h

theorem no_bigon (ok : A.Valid label) (p : Part D) :
    A.split.next (A.split.next p) ≠ p := by
  cases p <;> simp [split,next,ok.dual]

end Layout

end Planar.QCircuit
