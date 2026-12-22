module
public import Planar.QSector

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical
variable {V D F : Type} {n f nd m : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V} {d e : D} {T : A.Tree}
  {i j k l : Nat}

namespace Distances
variable (E : A.Distances w δ)
include E

theorem stem_path (ok : A.Valid face) (c : A.Canonical w) (dir : A.Directed w δ v T)
    (h : Meeting δ a b v x) (nz : A.stem w δ a b v d ≠ 0) : Via δ v (A.vertex d) x := by
  have both (e) (t : A.Uses w δ v e a ∨ A.Uses w δ v e b) (p : A.stem w δ a b v e ≠ 0) :
      Via δ v (A.vertex e) x ∧ Via δ v (A.End e) x := by
    rw [E.stem_taken ok c t] at p
    rcases t with u|u
    · exact E.through dir h u (fun e => p (by simp [light,u,e]))
    · exact E.through dir h.swap u (fun e => p (by simp [light,u,e]))
  rcases E.stem_support ok c nz with s|s
  · exact (both _ s nz).1
  · have diff : A.stem w δ a b v (A.rev d) ≠ 0 := by
      rw [stem_anti ok]; omega
    have t := (both _ s diff).2
    rwa [End,ok.dual] at t

theorem avoid_next (q : A.StepTo w δ v d) (p : ¬Via δ v (A.vertex d) x) :
    ¬Via δ v (A.End d) x := by
  have t := E.forward d x
  have u := E.triangle (A.vertex d) x v
  unfold Via at p ⊢
  unfold StepTo at q
  omega

end Distances

structure Sector (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (a b : D) (v : V) (P : D → Int) :
    Prop where
  changes : A.Spokes P a b
  trace : A.acrossEdge P = A.stem w δ (A.vertex a) (A.vertex b) v

namespace Sector
variable {a b : D} {P : D → Int} (p : A.Sector w δ a b v P)
  (ok : A.Valid face) (E : A.Distances w δ) (c : A.Canonical w) (dir : A.Directed w δ v T)
  (h : Meeting δ (A.vertex a) (A.vertex b) v x)
include p ok E c dir h

theorem quiet (no : ¬ Via δ v (A.vertex d) x) : P d = P (A.rev d) := by
  have z : A.stem w δ (A.vertex a) (A.vertex b) v d = 0 :=
    Classical.byContradiction fun t => no (E.stem_path ok c dir h t)
  rw [←p.trace,acrossEdge] at z
  omega

theorem rotate (no : ¬ Via δ v (A.vertex d) x) : P (A.rot d) = P d := by
  have k := p.changes (A.rev d)
  have a₁ : A.rot d ≠ a := fun e => no (by rw [←ok.stars.fixed d,e]; exact h.common.1)
  have b₁ : A.rot d ≠ b := fun e => no (by rw [←ok.stars.fixed d,e]; exact h.common.2)
  simp only [jump,next,ok.dual,light,ite_eq_right a₁,ite_eq_right b₁] at k
  have := p.quiet ok E c dir h no
  omega

theorem around (no : ¬ Via δ v (A.vertex d) x) (eq : A.vertex d = A.vertex e) :
    P d = P e := by
  let W t := ¬ Via δ v (A.vertex t) x ∧ P d = P t
  have keep (t) (b : W t) : W (A.rot t) :=
    ⟨by rw [ok.stars.fixed]; exact b.1,b.2.trans (p.rotate ok E c dir h b.1).symm⟩
  exact (Along.transport W keep ((ok.stars.iff _ _).mp eq) ⟨no,rfl⟩).2

theorem touch (probe : A.vertex e = v) (s : P d ≠ P e) : Via δ v (A.vertex d) x := by
  apply Classical.byContradiction
  intro ne
  let W u := ¬ Via δ v u x ∧ ∀ t, A.vertex t = u → P d = P t
  have initial : W (A.vertex d) := ⟨ne,fun _ eq => p.around ok E c dir h ne eq.symm⟩
  have pass : ∀ j, A.StepTo w δ v j → W (A.vertex j) → W (A.End j) := by
    rintro j q ⟨no,r⟩
    have u := E.avoid_next q no
    refine ⟨u,fun t eq => ?_⟩
    exact ((r j rfl).trans (p.quiet ok E c dir h no)).trans
      (p.around ok E c dir h (d:=A.rev j) u eq.symm)
  exact s ((E.path (z:=v) (P:=W) pass initial).2.1.2 _ probe)

end Sector

namespace Listing
variable (L : A.Listing face m) {b : (A.mirror face).Tree}

theorem valid_sector (G : A.Sphere face n nd f) (E : A.Distances w δ) (c : A.Canonical w)
    (dir : A.Directed w δ v T) (root : b.root = face L.first) (pair : Pair T b)
    (p : i < j) (q : j < m) : A.Sector w δ (L.atD i) (L.atD j) v (L.sector b i j) :=
  ⟨L.sector_step G root p q,L.sector_stem G E c dir root pair p q⟩

theorem accept (G : A.Sphere face n nd f) (E : A.Distances w δ) (c : A.Canonical w)
    (dir : A.Directed w δ v T) (root : b.root = face L.first) (pair : Pair T b)
    (h : Meeting δ (L.point i) (L.point j) v x) (probe : A.vertex e = v)
    (yes : L.sector b i j e = 0) (p : i ≤ k) (r : k ≤ j) (q : j < m) :
    Via δ v (L.point k) x := by
  rcases Nat.eq_or_lt_of_le r with rfl|lt
  · exact h.common.2
  have t := L.valid_sector G E c dir root pair (Nat.lt_of_le_of_lt p lt) q
  apply t.touch G.toValid E c dir h probe (d:=L.atD k)
  rw [L.at_face root (L.same k (by omega)),L.gap_between p lt q,yes]
  decide

end Listing
end Planar.QCircuit.Layout
