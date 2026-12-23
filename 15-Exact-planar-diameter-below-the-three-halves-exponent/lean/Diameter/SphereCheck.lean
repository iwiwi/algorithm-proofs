module

public import Diameter.Initial

@[expose] public section

/-!
# A finite checker for small spherical inputs

For testing the implementations on generated maps. The check is
deliberately independent of the efficient construction algorithms.
The check is outside their work bounds.
-/

namespace Diameter.SphereCheck

open Planar.QCircuit Planar.Target

variable {V D F : Type} {n h f : Nat}
  {I : Index V n} {J : Index D h} {K : Index F f} {A : Layout V D} {face : D → F}

section
variable [DecidableEq D] [DecidableEq V]

def follows (f : D → D) (y : D) : Nat → D → Bool
  | 0, x => decide (x = y)
  | k+1, x => if x = y then true else follows f y k (f x)

theorem reach {f : D → D} {x y : D} {k : Nat} (e : follows f y k x) : Along f x y := by
  induction k generalizing x with
  | zero => simp [follows] at e; subst x; exact .refl
  | succ k ih =>
    rw [follows] at e
    split at e
    · subst x; exact .refl
    exact (Along.single _ _).trans (ih e)

def checkOrbits (I : Index V n) (J : Index D h) (a : D → V) (f : D → D) :=
  (I.list.all fun x => J.list.any fun d => a d == x) &&
    J.list.all fun d => a (f d) == a d &&
      J.list.all fun e => a d != a e || follows f e h d

theorem orbits {a : D → V} {g : D → D} (p : checkOrbits I J a g) : Orbits g a := by
  obtain ⟨full,each⟩ := Bool.and_eq_true_iff.mp p
  have q (d) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp each d (J.all d))
  constructor
  · intro x
    obtain ⟨d,_,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp full _ (I.all x))
    exact ⟨d,eq_of_beq e⟩
  intro x y
  constructor
  · intro same
    have r := List.all_eq_true.mp (q x).2 y (J.all y)
    simp [same] at r
    exact reach r
  exact Along.invariant (fun d => eq_of_beq (q d).1)

def checkDistance (A : Layout V D) (I : Index V n) (J : Index D h)
    (root : V) (hgt : V → Nat) :=
  I.list.all fun x => x == root || J.list.any fun d =>
    A.vertex d == x && decide (hgt (A.End d) < hgt x)

omit [DecidableEq D] in
theorem linked {root : V} {hgt : V → Nat} (dual : ∀ d, A.rev (A.rev d) = d)
    (p : checkDistance A I J root hgt) : A.Linked := by
  have lower (x : V) (e : x ≠ root) :
      ∃ d, A.vertex d = x ∧ hgt (A.End d) < hgt x := by
    have h := List.all_eq_true.mp p _ (I.all x)
    simp [e,J.all] at h
    exact h
  intro P step x y a
  have eq (x : V) : P x ↔ P root := by
    suffices q : ∀ i, ∀ v, hgt v = i → (P v ↔ P root) from q _ x rfl
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro v e
      by_cases r : v = root
      · rw [r]
      obtain ⟨d,rfl,h⟩ := lower _ r
      have same := ih _ (by rw [←e]; exact h) (A.End d) rfl
      exact ⟨fun t => same.mp (step _ t),fun t => by
        have u := step (A.rev d) (same.mpr t)
        rwa [dual] at u⟩
  exact (eq y).mpr ((eq x).mp a)

variable [DecidableEq F]

def test (A : Layout V D) (I : Index V n) (J : Index D h) (K : Index F f)
    (face : D → F) (root : V) (hgt : V → Nat) :=
  decide (2*(n+f) = h+4) && checkOrbits I J A.vertex A.rot &&
    checkOrbits K J face A.next && checkDistance A I J root hgt &&
    J.list.all fun d => A.rev (A.rev d) == d && A.rev d != d &&
      A.vertex d != A.End d && A.next (A.next (A.next d)) == d

theorem sound {root : V} {hgt : V → Nat} (p : test A I J K face root hgt) :
    Start.Legal A := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,J.all,
    bne_iff_ne,beq_iff_eq,true_implies] at p
  obtain ⟨⟨⟨⟨euler,a⟩,b⟩,c⟩,facts⟩ := p
  have dual := fun d => (facts d).1.1.1
  exact ⟨⟨F,face,n,h,f,⟨⟨⟨dual,fun d => (facts d).1.1.2,orbits a,orbits b,
    linked dual c⟩,I,J,K,euler⟩⟩⟩,fun d => (facts d).1.2,fun d => (facts d).2⟩

end
end Diameter.SphereCheck
