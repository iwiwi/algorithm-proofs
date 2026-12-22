module
public import Reach.Extract

@[expose] public section

/-! The precise geometric inputs for the two-sheet boundary merge. These
conditions are hypotheses, not additional axioms. The corresponding
drawing arguments belong to the mathematical report. -/
namespace Reach.Extract
open Gap Signs
variable {W V : Type}

def hub (E : Rel W) (S : PredV W) : Rel (Option W)
  | none, some v => S v
  | some u, some v => E u v
  | _, _ => False

theorem inject {E : Rel W} (S : PredV W) {u v : W} (r : Path E u v) :
    Path (hub E S) (some u) (some v) := by
  induction r with
  | nil => exact .nil
  | step _ e ih => exact ih.step e

theorem hub_old {E : Rel W} (S : PredV W) {u v : W} :
    Path (hub E S) (some u) (some v) ↔ Path E u v := by
  refine ⟨?_, inject S⟩
  intro h
  suffices ∀ q, Path (hub E S) (some u) q → ∃ y, q = some y ∧ Path E u y by
    obtain ⟨y,e,p⟩ := this _ h
    exact Option.some.inj e |>.symm ▸ p
  intro q r
  induction r with
  | nil => exact ⟨u,rfl,.nil⟩
  | @step a b _ e ih =>
    obtain ⟨x,rfl,p⟩ := ih
    cases b with
    | none => exact False.elim e
    | some b => exact ⟨b,rfl,p.step e⟩

def turn (z : Nat → V) (n : Nat) (d : Bool) (i : Nat) :=
  if i < n then (z i,d) else (z (i-n),!d)

variable {E H : Net V} {T S : PredV V} {z : Nat → V} {n : Nat} {p : Sheet V}

def Active (E : Net V) (S : PredV V) (z : Nat → V) (n : Nat) :=
  ∀ i, i < n → ∃ x, S x ∧ Path (plain E) x (z i)

def HubFace (E : Net V) (S : PredV V) (z : Nat → V) (n : Nat) :=
  ∀ d, Facial (hub E (liftSet S)) (fun i => some (turn z n d i)) (2*n)

/-- The two copies of each active target are reached by the source hub. -/
theorem active_full (deck : Sym E) (active : Active E S z n) (d : Bool) :
    signature (hub E (liftSet S)) (fun i => some (turn z n d i)) (2*n) none =
    (fun i => i < 2*n) := by
  funext i
  apply propext
  refine ⟨fun h => h.1,fun hi => ⟨hi,?_⟩⟩
  have aux (j : Nat) (hj : j < n) (a : Bool) :
      Path (hub E (liftSet S)) none (some (z j,a)) := by
    obtain ⟨x,s,r⟩ := active _ hj
    obtain ⟨b,l⟩ := deck.lift r false
    by_cases t : b = a
    · subst b
      exact (Path.edge (E := hub E (liftSet S)) (x := none) (y := some (x,false)) s).trans
        (inject _ l)
    · have eq : a = (!b) := by cases a <;> cases b <;> simp_all
      subst a
      exact (Path.edge (E := hub E (liftSet S)) (x := none) (y := some (x,true)) s).trans
        (inject _ (deck.trace l))
  simp only [turn]
  split
  · exact aux _ (by omega) _
  · exact aux _ (by omega) _

theorem from_hub (deck : Sym E) (active : Active E S z n)
    (face : HubFace E S z n) (p : Sheet V) : consecutive E p z n := by
  intro d
  have t := one_gap (face d) (some p) none
  rw [active_full deck active] at t
  have old : signature (hub E (liftSet S)) (fun i => some (turn z n d i)) (2*n) (some p) =
      half E p z n d := by
    funext i
    unfold signature half turn
    simp only [hub_old]
    split <;> rfl
  rw [old] at t
  exact t

/-- Combinatorial consequence of drawing the odd walk. If two paths
to two sheets of one vertex stay in the lift of a vertex set D, every
path between the two branch holes meets D. -/
def OddBarrier (E : Net V) (S : PredV V) (z : Nat → V) (n : Nat) :=
  ∀ (D : PredV V) (v : Sheet V) (x : V) (a b : Bool), a ≠ b →
    Path (fun u w => E u w ∧ D u.1 ∧ D w.1) v (x,a) →
    Path (fun u w => E u w ∧ D u.1 ∧ D w.1) v (x,b) →
    ∀ s, S s → ∀ i, i < n →
    Path (fun u w => plain E u w ∧ ¬D u ∧ ¬D w) s (z i) → False

theorem saturation (active : Active E S z n) (barrier : OddBarrier E S z n)
    (amb : ¬Single E p) (i : Nat) (hi : i < n) :
    Path (plain E) p.1 (z i) := by
  classical
  obtain ⟨s,ss,r⟩ := active _ hi
  by_cases hit : Path (plain E) p.1 (z i)
  · exact hit
  apply False.elim
  apply amb
  intro x a b u v
  by_cases eq : a = b
  · exact eq
  apply False.elim
  let D := Path (plain E) p.1
  have cvt (j : Bool) (r : Path E p (x,j)) :
      Path (fun a b => E a b ∧ D a.1 ∧ D b.1) p (x,j) :=
    path_in_region (liftSet D) r (fun _ pr _ => descend pr)
  exact barrier D p x a b eq (cvt a u) (cvt b v) s ss i hi (paths_avoiding r hit)

/-- Correctness of the two extrema rule under the two geometric conditions. -/
theorem cross (cert : Cert E H T) (hp : T p.1)
    (terms : ∀ i, i < n → T (z i)) (active : Active E S z n)
    (face : HubFace E S z n) (barrier : OddBarrier E S z n)
    {i : Nat} (hi : i < n) :
    Path (plain E) p.1 (z i) ↔ ∃ d, span (hits H p z n d) i :=
  extract_cross cert hp terms (fun _ => from_hub cert.trueDeck active face p)
    (saturation active barrier) hi

end Reach.Extract
