module
public import Planar.QFlow

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V D F : Type} {n f h : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V} {d : D}

def key (δ : V → V → Nat) (a b v : V) : Int := (δ a v : Int) - δ b v

def envelope (δ : V → V → Nat) (a b : V) (k : Int) (x : V) :=
  -min (δ a x : Int) (δ b x + k)

noncomputable def stem (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (a b v : V) :=
  fun d => A.sent w δ a v d - A.sent w δ b v d

theorem stem_anti (ok : A.Valid face) (w : D → Nat) (δ : V → V → Nat) (a b v : V) :
    A.Anti (A.stem w δ a b v) := (sent_anti ok _ _ _ _).sub (sent_anti ok _ _ _ _)

theorem stem_swap (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (a b v : V) (d : D) :
    A.stem w δ b a v d = - A.stem w δ a b v d := by unfold stem; omega

theorem Tight.opp {p : V → Int} (ok : A.Valid face) (c : A.Canonical w)
    (e : A.Tight w p d) : ¬ A.Tight w p (A.rev d) := by
  have t := c.positive d
  intro u
  rw [Tight,grad_anti ok,e] at u
  omega

namespace Distances
variable (E : A.Distances w δ)
include E

theorem backward (x : V) (d : D) : δ x (A.End d) ≤ δ x (A.vertex d) + w d :=
  Nat.le_trans (E.triangle _ _ _) (Nat.add_le_add_left (E.single d) _)

theorem prefix_step (p : A.Uses w δ v d a) :
    δ a (A.End d) = δ a (A.vertex d)+w d ∧ Via δ v a (A.End d) := by
  have t := E.triangle a (A.End d) v
  have l := E.backward a d
  unfold Uses at p
  unfold Via
  omega

theorem tight_stem (p : A.Uses w δ v d a ∨ A.Uses w δ v d b) :
    A.Tight w (envelope δ a b (key δ a b v)) d := by
  have l := E.triangle a (A.End d) v
  have r := E.triangle b (A.End d) v
  have u := E.backward a d
  have t := E.backward b d
  simp only [Tight,grad,envelope,key]
  unfold Uses at p
  omega

theorem stem_pairing (ok : A.Valid face) (c : A.Canonical w) (I : Index D h)
    (a b v : V) (u : V → Int) :
    pairSum I (A.stem w δ a b v) (A.grad u) = 2*(u a-u b) := by
  unfold stem
  rw [pair_sub,E.pairing ok c,E.pairing ok c]
  omega

theorem stem_support (ok : A.Valid face) (c : A.Canonical w)
    (q : A.stem w δ a b v d ≠ 0) :
    (A.Uses w δ v d a ∨ A.Uses w δ v d b) ∨
      (A.Uses w δ v (A.rev d) a ∨ A.Uses w δ v (A.rev d) b) := by
  by_cases k : A.sent w δ a v d = 0
  · have p : A.sent w δ b v d ≠ 0 := by
      intro e
      exact q (by rw [stem,k,e,Int.sub_self])
    exact ((E.sent_ne ok c b v d).mp p).imp Or.inr Or.inr
  · exact ((E.sent_ne ok c a v d).mp k).imp Or.inl Or.inl

/-- A single tree supports the two complete pairs of tight paths.
    A circulation carried by this tree must be zero. -/
theorem equal_stems (G : A.Sphere face n h f) (c : A.Canonical w)
    (k : key δ a b v = key δ a b t) : A.stem w δ a b v = A.stem w δ a b t := by
  obtain ⟨T,all⟩ := c.forest (envelope δ a b (key δ a b v))
  have inside (u : V) (eq : key δ a b v = key δ a b u) (d : D)
      (ne : A.stem w δ a b u d ≠ 0) : T.on d := by
    rw [eq] at all
    rcases E.stem_support G.toValid c ne with g|g
    · exact all _ (E.tight_stem g)
    · exact (T.sym d).mpr (all _ (E.tight_stem g))
  have closed : A.Circulation G.darts (fun d => A.stem w δ a b v d - A.stem w δ a b t d) := by
    refine ⟨(stem_anti G.toValid w δ a b _).sub (stem_anti G.toValid w δ a b _),fun u => ?_⟩
    rw [pair_sub,E.stem_pairing G.toValid c,E.stem_pairing G.toValid c,Int.sub_self]
  have h (d) (ne : A.stem w δ a b v d - A.stem w δ a b t d ≠ 0) : T.on d := by
    by_cases p : A.stem w δ a b v d = 0
    · exact inside _ k _ (by omega)
    · exact inside _ rfl _ p
  exact funext (fun d => Int.sub_eq_zero.mp (closed.tree G.toValid h d))

theorem stem_taken (ok : A.Valid face) (c : A.Canonical w)
    (p : A.Uses w δ v d a ∨ A.Uses w δ v d b) :
    A.stem w δ a b v d = light (A.Uses w δ v d a) - light (A.Uses w δ v d b) := by
  have z := (E.tight_stem p).opp ok c
  have u : ¬A.Uses w δ v (A.rev d) a := fun f => z (E.tight_stem (.inl f))
  have v : ¬A.Uses w δ v (A.rev d) b := fun f => z (E.tight_stem (.inr f))
  simp [stem,sent,light,u,v]

theorem copied (G : A.Sphere face n h f) (c : A.Canonical w)
    (k : key δ a b v = key δ a b t) (p : A.Uses w δ v d a)
    (ne : A.stem w δ a b v d ≠ 0) : A.Uses w δ t d a := by
  have same := E.equal_stems G c k
  have l := E.stem_taken G.toValid c (b:=b) (.inl p)
  have nz : A.stem w δ a b t d ≠ 0 := by rwa [←same]
  rcases E.stem_support G.toValid c nz with u|u
  · have r := E.stem_taken G.toValid c u
    rw [same,r] at l
    rw [r] at nz
    by_cases m : A.Uses w δ t d a
    · exact m
    · simp [light,p,m] at l nz
      split at l <;> split at l <;> simp_all
  · have h := E.tight_stem (b:=b) (.inl p)
    rw [k] at h
    exact False.elim (h.opp G.toValid c (E.tight_stem u))

end Distances
end Planar.QCircuit.Layout
