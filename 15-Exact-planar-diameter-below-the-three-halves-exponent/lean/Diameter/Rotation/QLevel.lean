module

public import Diameter.Rotation.QStripe

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f i j k : Nat}
  {a : A.Tree} {Q : F → Prop} {d e u v w : D}

def peak (a : A.Tree) (e : D) := max (a.depth (A.vertex e)) (a.depth (A.End e))

def Down (a : A.Tree) (k : Nat) (d : D) :=
  a.depth (A.vertex d) = k ∧ a.depth (A.End d)+1 = k

structure Cycle (a : A.Tree) (face : D → F) (Q : F → Prop) (e : D) : Prop where
  valid : A.Valid face
  bfs : a.Shallow (fun _ => True)
  ne : A.vertex e ≠ A.End e
  edges : ∀ d, A.Cross face Q d ↔ A.Edge d e ∨ Trail a (A.vertex e) (A.End e) d

theorem Down.one (l : Down a i d) : a.depth (A.End d) < a.depth (A.vertex d) := by
  obtain ⟨a,b⟩ := l; omega

theorem Down.peak (l : Down a i d) : peak a d = i := by
  unfold Layout.peak
  obtain ⟨a,b⟩ := l; omega

theorem Edge.high (a : A.Tree) (edge : A.Edge d e) : peak a d = peak a e := by
  rcases edge with rfl|rfl
  · rfl
  · unfold peak End
    rw [a.dual,Nat.max_comm]

theorem Down.forward (p : Down a k d) (q : Down a k u) (eq : A.Edge d u) : d = u := by
  rcases eq with eq|rfl
  · exact eq
  · have g := p.one
    have h := q.one
    unfold End at *
    rw [a.dual] at g
    omega

theorem Tree.Up.down (p : a.Up d) : Down a (a.depth (A.vertex d)) d := by
  have e := a.rise _ p.1
  rw [p.2] at e
  exact ⟨rfl,e.symm⟩

theorem slopes (a : A.Tree) (bfs : a.Shallow (fun _ => True)) (d) :
    Down a (peak a d) d ∨ Down a (peak a d) (A.rev d) ∨ Horizontal a (peak a d) d := by
  have x := bfs d trivial
  have y := bfs (A.rev d) trivial
  unfold Down Horizontal peak End
  unfold End at *
  rw [a.dual] at y ⊢
  omega

namespace Cycle

variable (c : Cycle a face Q e)
include c

theorem up (h : A.Cross face Q d) (p : Down a k d) :
    A.Edge d e ∨ (a.Up d ∧ a.Under (A.vertex d) (A.vertex e) ≠ a.Under (A.vertex d) (A.End e)) := by
  rcases (c.edges d).mp h with hit|⟨_,x,nx,b,diff⟩
  · exact .inl hit
  rcases b with rfl|rfl
  · exact .inr ⟨a.up_pick nx,by rwa [a.origin]⟩
  · have g := p.one
    have t := a.up_strict (a.up_pick nx)
    unfold End at *
    rw [a.dual] at g
    omega

theorem level (h : A.Cross face Q d) (p : Down a k d) :
    A.Edge d e ∨ (a.Up d ∧ (a.Under (A.vertex d) (A.vertex e) ∨
      a.Under (A.vertex d) (A.End e))) := by
  rcases c.up h p with hit|⟨on,ne⟩
  · exact .inl hit
  · exact .inr ⟨on,Classical.byContradiction fun no =>
      ne (propext ⟨fun a => False.elim (no (.inl a)),fun b => False.elim (no (.inr b))⟩)⟩

theorem top (h : A.Cross face Q d) (p : Down a k d) : k ≤ peak a e := by
  rcases c.level h p with eq|⟨_,t|t⟩
  · rw [←eq.high a,p.peak]; exact Nat.le_refl _
  · exact Nat.le_trans (p.1 ▸ t.le) (Nat.le_max_left _ _)
  · exact Nat.le_trans (p.1 ▸ t.le) (Nat.le_max_right _ _)

theorem flat (h : A.Cross face Q d) (p : Horizontal a k d) : A.Edge d e := by
  rcases (c.edges d).mp h with hit|⟨on,_⟩
  · exact hit
  obtain ⟨l,r⟩ := p
  rcases on with q|q
  · have := a.up_strict q; omega
  · have := a.up_strict q
    unfold End at *
    rw [a.dual] at this
    omega

omit c in
theorem same (p : Down a k d) (q : Down a k u) (x : V)
    (m : a.Up d ∧ a.Under (A.vertex d) x)
    (n : a.Up u ∧ a.Under (A.vertex u) x) : d = u := by
  have eq := m.2.same n.2 (p.1.trans q.1.symm)
  exact m.1.2.symm.trans ((congrArg a.pick eq).trans n.1.2)

theorem extra (p : Down a k d) (exc : A.Edge d e)
    (q : Down a k u) (h : A.Cross face Q u) (nu : u ≠ d)
    (r : Down a k v) (g : A.Cross face Q v) (nv : v ≠ d) : u = v := by
  have force {w} (dw : Down a k w) (hit : A.Cross face Q w) (ne : w ≠ d) :
      a.Up w ∧ a.Under (A.vertex w) (A.vertex d) := by
    rcases c.level hit dw with b|⟨on,anc⟩
    · exact False.elim (ne (dw.forward p (b.trans c.valid (exc.flip c.valid))))
    · refine ⟨on,?_⟩
      have z : ¬a.Under (A.vertex w) (A.End d) := by
        intro t
        have := t.le
        have := dw.1
        have := p.2
        omega
      rcases exc with rfl|rfl
      · exact anc.resolve_right z
      · rw [End,a.dual] at z
        exact anc.resolve_left z
  exact same q r _ (force q h nu) (force r g nv)

theorem two (p : Down a k d) (h : A.Cross face Q d)
    (q : Down a k u) (g : A.Cross face Q u) (ne : d ≠ u)
    (r : Down a k v) (t : A.Cross face Q v) : v = d ∨ v = u := by
  by_cases vx : v = d
  · exact .inl vx
  by_cases vy : v = u
  · exact .inr vy
  rcases c.level h p with b|⟨b,l⟩
  · exact .inr (c.extra p b r t vx q g (Ne.symm ne))
  rcases c.level g q with m|⟨m,s⟩
  · exact .inl (c.extra q m r t vy p h ne)
  rcases c.level t r with z|⟨z,a⟩
  · exact False.elim (ne (c.extra r z p h (Ne.symm vx) q g (Ne.symm vy)))
  rcases l with l|l <;> rcases s with s|s <;> rcases a with a|a <;>
    first | exact .inl (same r p _ ⟨z,a⟩ ⟨b,l⟩)
          | exact .inr (same r q _ ⟨z,a⟩ ⟨m,s⟩)
          | exact False.elim (ne (same p q _ ⟨b,l⟩ ⟨m,s⟩))

end Cycle
end Planar.QCircuit.Layout
