module

public import Diameter.Rotation.QSize

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {a : A.Tree} {x y : V}

def Tree.branch (a : A.Tree) (d : D) (y : V) :=
  a.Up (A.rev d) ∧ a.Under (A.End d) y

theorem Tree.Under.via (p : a.Under x y) :
    y = x ∨ ∃ d, A.vertex d = x ∧ a.branch d y := by
  induction p with
  | self => exact .inl rfl
  | child u nu m ih =>
    right
    rcases ih with eq|⟨d,h,r,t⟩
    · refine ⟨_,eq,?_⟩
      change a.branch (A.rev (a.pick u)) u
      rw [branch,End,a.dual,a.origin]
      exact ⟨a.up_pick nu,.self⟩
    · exact ⟨d,h,r,.child _ nu t⟩

theorem Tree.whole (a : A.Tree) (I : Index V n) (w : V → Nat) :
    I.mass w (a.Under a.root) = I.weight w := by
  have e : a.Under a.root = fun _ => True := by funext x; exact propext (iff_true_intro (a.start x))
  rw [e,I.all_mass]

def Balanced (I : Index F f) (w : F → Nat) (r : Nat) (P : F → Prop) :=
  I.weight w ≤ r*I.mass w P ∧ I.weight w ≤ r*I.mass w (Neg P)

theorem middle (ok : A.Valid face) (tri : A.Tri) (b : (A.mirror face).Tree)
    (I : Index F f) (w : F → Nat) (pos : 0 < I.weight w)
    (small : ∀ x, 4*w x ≤ I.weight w) :
    ∃ x, x ≠ b.root ∧ Balanced I w 4 (b.Under x) := by
  let big x := 3*I.weight w < 4*I.mass w (b.Under x)
  have first : big b.root := by unfold big; rw [b.whole]; omega
  obtain ⟨x,t,worst⟩ := I.maximum b.depth big ⟨_,first⟩
  unfold big at t worst
  apply Classical.byContradiction
  intro no
  let B := A.mirror face
  have low (d) (eq : face d = x) : 4*I.mass w (b.branch d) < I.weight w := by
    by_cases up : b.Up (A.rev d)
    · let y := B.End d
      have ny : y ≠ b.root := up.1
      have deep : b.depth x < b.depth y := by
        have h := b.up_strict up
        change b.depth (face (A.rev (A.rev d))) < _ at h
        rwa [ok.dual,eq] at h
      have bound : 4*I.mass w (b.Under y) ≤ 3*I.weight w :=
        Nat.le_of_not_lt (fun l => Nat.not_le_of_lt deep (worst y l))
      have all := I.split_mass w (b.Under y)
      have sub := I.mono w (P:=b.branch d) (Q:=b.Under y) (fun _ p => p.2)
      apply Nat.lt_of_not_le
      intro bad
      exact no ⟨y,ny,by unfold Balanced; omega⟩
    · rw [I.zero w (fun _ g => up g.1)]
      omega
  let d := b.pick x
  have src : face d = x := b.origin x
  have le := small x
  have f0 := low d src
  have f1 := low (A.next d) ((ok.regions.fixed _).trans src)
  have f2 := low (A.next (A.next d)) ((ok.regions.fixed _).trans ((ok.regions.fixed _).trans src))
  let Q₁ u := b.branch (A.next d) u ∨ b.branch (A.next (A.next d)) u
  let Q₀ u := b.branch d u ∨ Q₁ u
  have cover (u) (p : b.Under x u) : u = x ∨ Q₀ u := by
    rcases p.via with r|⟨e,eq,h⟩
    · exact .inl r
    · right
      rcases corner ok tri (src.trans eq.symm) with rfl|rfl|rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have h0 := I.join w (Q:=fun u => u=x) (R:=Q₀) cover
  rw [I.one] at h0
  have h1 := I.join w (P:=Q₀) (Q:=b.branch d) (R:=Q₁) (fun _ h => h)
  have h2 := I.join w (P:=Q₁) (Q:=b.branch (A.next d)) (R:=b.branch (A.next (A.next d)))
    (fun _ h => h)
  by_cases r : x = b.root
  · have all := b.whole I w
    rw [←r] at all
    omega
  · have blocked : I.mass w (b.branch d) = 0 :=
      I.zero w (fun _ m => b.opposite (b.up_pick r) m.1)
    omega

theorem balanced_cycle (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (w : F → Nat) (pos : 0 < G.faces.weight w)
    (small : ∀ x, 4*w x ≤ G.faces.weight w) (root : V) (sink : F) :
    ∃ (a : A.Tree) (P : F → Prop) (e : D),
      Cycle a face P e ∧ Balanced G.faces w 4 P := by
  obtain ⟨a,_,l,b,_,ab⟩ := seeds G root sink
  obtain ⟨x,nx,bal⟩ := middle G.toValid tri b G.faces w pos small
  exact ⟨_,_,_,⟨G.toValid,l,simple _,ab.boundary G.toValid G.darts nx⟩,bal⟩

end Planar.QCircuit.Layout
