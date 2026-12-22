module
public import Planar.QJump

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V D F : Type} {n f h m : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V} {d e : D} {T : A.Tree}
  {i j k l : Nat}

namespace Tree
variable (b : A.Tree)

/-- When the tree is dual this is the first gap hit at the root face. -/
noncomputable def ray (d : D) : D :=
  if _p : A.vertex d = b.root then d else ray (A.rev (b.pick (A.vertex d)))
termination_by b.depth (A.vertex d)
decreasing_by exact b.less _p

theorem at_root (e : A.vertex d = b.root) : b.ray d = d := by rw [ray,dite_eq_left e]

theorem ray_root (d : D) : A.vertex (b.ray d) = b.root := by
  by_cases p : A.vertex d = b.root
  · rwa [b.at_root p]
  · rw [ray,dite_eq_right p]
    exact ray_root _
termination_by b.depth (A.vertex d)
decreasing_by exact b.less p

theorem ray_same (q : A.vertex d ≠ b.root) (u : A.vertex d = A.vertex e) : b.ray d = b.ray e := by
  have ne : A.vertex e ≠ b.root := u ▸ q
  conv => lhs; rw [ray,dite_eq_right q]
  conv => rhs; rw [ray,dite_eq_right ne]
  rw [u]

theorem ray_up (t : b.Up d) : b.ray d = b.ray (A.rev d) := by
  conv => lhs; rw [ray,dite_eq_right t.1,t.2]

theorem ray_edge (t : b.on d) : b.ray d = b.ray (A.rev d) := by
  rcases t with h|h
  · exact b.ray_up h
  · have p := b.ray_up h
    rw [b.dual] at p
    exact p.symm

end Tree

namespace Listing
variable (L : A.Listing face m) {b : (A.mirror face).Tree}

noncomputable def sector (L : A.Listing face m) (b : (A.mirror face).Tree) (i j : Nat) (d : D) :=
  L.gap i j (b.ray d)

theorem at_face (root : b.root = face L.first) (same : face L.first = face d) :
    L.sector b i j d = L.gap i j d := by
  unfold sector
  rw [b.at_root (show (A.mirror face).vertex d = b.root from same.symm.trans root.symm)]

theorem sector_step (G : A.Sphere face n h f) (root : b.root = face L.first) (p : i < j) (q : j < m) :
    A.Spokes (L.sector b i j) (L.atD i) (L.atD j) := by
  intro d
  by_cases z : face L.first = face d
  · rw [jump,L.at_face root (z.trans (G.regions.fixed d).symm),L.at_face root z]
    exact L.gap_step G p q z
  · have u : (A.mirror face).vertex d ≠ b.root := fun h => z (root.symm.trans h.symm)
    have t := b.ray_same (e:=A.next d) u (G.regions.fixed d).symm
    have ne (k) (l : k < m) : A.next d ≠ L.atD k :=
      fun e => z ((L.same k l).trans ((congrArg face e).symm.trans (G.regions.fixed _)))
    simp [jump,sector,t,light,ne i (by omega),ne j q]

theorem sector_stem (G : A.Sphere face n h f) (E : A.Distances w δ) (c : A.Canonical w)
    (dir : A.Directed w δ v T) (root : b.root = face L.first) (pair : Pair T b)
    (p : i < j) (q : j < m) :
    A.acrossEdge (L.sector b i j) = A.stem w δ (L.point i) (L.point j) v := by
  let P := L.sector b i j
  let J := A.stem w δ (L.point i) (L.point j) v
  have closed : A.Circulation G.darts (fun d => A.acrossEdge P d - J d) := by
    refine ⟨(edge_anti G.toValid P).sub (stem_anti G.toValid w δ _ _ _),fun u => ?_⟩
    unfold J P
    rw [pair_sub,(L.sector_step G root p q).pairing G.toValid,E.stem_pairing G.toValid c]
    exact Int.sub_self _
  have inside (d) (ne : A.acrossEdge P d - J d ≠ 0) : T.on d := by
    apply (pair.cover d).resolve_right
    intro dual
    have r : b.ray d = b.ray (A.rev d) := b.ray_edge dual
    have t : J d = 0 := by
      apply Classical.byContradiction
      intro no
      apply pair.disjoint d _ dual
      rcases E.stem_support G.toValid c no with (g|g)|(g|g)
      · exact .inl ((E.uses_iff dir ..).mp g).1
      · exact .inl ((E.uses_iff dir ..).mp g).1
      · exact .inr ((E.uses_iff dir ..).mp g).1
      · exact .inr ((E.uses_iff dir ..).mp g).1
    exact ne (by simp [acrossEdge,P,sector,r,t])
  exact funext (fun d => Int.sub_eq_zero.mp (closed.tree G.toValid inside d))

theorem sector_one (b : (A.mirror face).Tree) (d : D) (_p : i < j) (q : j ≤ k) (r : k < l)
    (u : l < m) (left : L.sector b i j d ≠ 0) : L.sector b k l d = 0 := by
  have v : L.number j ≤ L.number k := by
    rcases Nat.eq_or_lt_of_le q with rfl|t
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (L.strict t (by omega))
  unfold sector gap light InsideGap at *
  split at left <;> split <;> omega

end Listing
end Planar.QCircuit.Layout
