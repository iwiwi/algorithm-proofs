module

public import Diameter.Rotation.QLevel

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f i j k : Nat}
  {a : A.Tree} {s : Stripe a face} {P Q R : F → Prop} {d e u : D}

def Stripe.trim (s : Stripe a face) (P : F → Prop) := fun v => s.core v ∧ P v

def Stripe.Sub (s : Stripe a face) (P R : F → Prop) :=
  ∀ d, A.Cross face R d → A.Cross face (s.trim P) d

structure Fits (s : Stripe a face) (P : F → Prop) (e : D) : Prop where
  band : ∀ d, s.Internal d → A.Cross face P d →
    s.lo ≤ a.depth (A.vertex d) ∧ a.depth (A.vertex d) ≤ s.hi
  quiet : peak a e ≤ s.hi → ∀ y, ¬s.top y

theorem Stripe.Sub.interior (sub : s.Sub P R) (p : A.Cross face R d) (i : s.Internal d) :
    A.Cross face P d := by
  intro eq
  exact sub _ p (propext (by simp only [trim,eq,i.1,i.2]))

theorem Stripe.Sub.rim (sub : s.Sub P R) (p : A.Cross face R d) (i : ¬s.Internal d) :
    Horizontal a s.lo d ∨ Horizontal a s.hi d := by
  rcases s.exterior P (sub _ p) i with l|r
  · exact .inl (s.left.level _ l)
  · exact .inr (s.right.level _ r)

theorem Stripe.Sub.down (sub : s.Sub P R) (p : A.Cross face R d) (z : Down a k d) :
    s.Internal d ∧ A.Cross face P d := by
  have t : s.Internal d := by
    apply Classical.byContradiction
    intro no
    have := z.one
    rcases sub.rim p no with ⟨l,r⟩|⟨l,r⟩ <;> omega
  exact ⟨t,sub.interior p t⟩

theorem Stripe.Internal.flip (ok : A.Valid face) (t : s.Internal d) : s.Internal (A.rev d) :=
  ⟨t.2,by rw [ok.dual]; exact t.1⟩

def stepsAt (a : A.Tree) (face : D → F) (R : F → Prop) (k : Nat) :=
  ∃ d, A.Cross face R d ∧ Down a k d

def roof (s : Stripe a face) (e : D) := min s.hi (peak a e)

namespace Cycle
variable (c : Cycle a face P e) (b : Fits s P e) (sub : s.Sub P R)
include c b sub

omit b in
theorem advance (t : stepsAt a face R k) (lo : s.lo < k) (lt : k < roof s e) :
    stepsAt a face R (k+1) := by
  obtain ⟨x,cx,dx⟩ := t
  obtain ⟨y,eq,cy,ne⟩ := other c.valid cx
  have dep := dx.1
  have src := (congrArg a.depth eq).trans dep
  unfold roof at lt
  have iy : s.Internal y := by
    apply Classical.byContradiction
    intro no
    rcases sub.rim cy no with ⟨l,r⟩|⟨l,r⟩ <;> omega
  have py := sub.interior cy iy
  have px := (sub.down cx dx).2
  rcases slopes a c.bfs y with l|r|f
  · have sy := l.1
    have ax := (c.up px dx).resolve_left (by intro m; have := m.high a; rw [dx.peak] at this; omega)
    have ay := (c.up py l).resolve_left (by intro m; have := m.high a; omega)
    exact False.elim (ne (ay.1.2.symm.trans ((congrArg a.pick eq).trans ax.1.2)))
  · have alt : A.End (A.rev y) = A.vertex y := by rw [End,a.dual]
    have rise := r.2
    rw [alt,eq,dep] at rise
    exact ⟨_,cy.turn c.valid,by rwa [rise]⟩
  · have := (c.flat py f).high a
    have := f.1
    omega

omit b in
theorem ascend (t : stepsAt a face R k) (lo : s.lo < k) (le : k ≤ roof s e) :
    stepsAt a face R (roof s e) := by
  have go : ∀ j i, i+j = roof s e → s.lo < i → stepsAt a face R i →
      stepsAt a face R (roof s e) := by
    intro j
    induction j with
    | zero =>
      intro i eq _ h
      rwa [←eq]
    | succ j ih =>
      intro i eq small h
      exact ih (i+1) (by omega) (by omega) (c.advance sub h small (by omega))
  exact go (roof s e - k) _ (by omega) lo t

theorem around (p : A.Cross face R d) (int : s.Internal d) (z : Horizontal a k d)
    (lo : s.lo < k) : stepsAt a face R k := by
  have py := sub.interior p int
  have exc := c.flat py z
  have height : peak a e = k := by
    rw [←exc.high a,Layout.peak,z.1,z.2,Nat.max_self]
  have small := (b.band d int py).2
  have off := b.quiet (by rw [height]; have := z.1; omega)
  obtain ⟨u,eq,q,ne⟩ := other c.valid p
  have src := (congrArg a.depth eq).trans z.1
  have iu : s.Internal u := by
    apply Classical.byContradiction
    intro no
    rcases s.exterior P (sub _ q) no with l|r
    · have := (s.left.level _ l).1; omega
    · exact r (propext (by simp [off]))
  have v := sub.interior q iu
  rcases slopes a c.bfs u with l|r|f
  · have h := l.1.symm.trans src
    exact ⟨_,q,h ▸ l⟩
  · have h := c.top (v.turn c.valid) r
    have rise := r.2
    rw [End,a.dual,src] at rise
    omega
  · have pair := (c.flat v f).trans c.valid (exc.flip c.valid)
    rcases pair with rfl|rfl
    · contradiction
    · rcases exc with rfl|rfl
      · exact False.elim (c.ne eq.symm)
      · rw [a.dual] at eq
        exact False.elim (c.ne eq)

theorem anchor (p : A.Cross face R d) (int : s.Internal d) :
    (s.lo < peak a e ∧ stepsAt a face R (roof s e)) ∨
    (peak a e = s.lo ∧ A.Edge d e) := by
  have pd := sub.interior p int
  have fromDown : ∀ x, A.Cross face R x → Down a (peak a d) x →
      s.lo < peak a e ∧ stepsAt a face R (roof s e) := by
    intro x h q
    obtain ⟨m,u⟩ := sub.down h q
    have h1 := b.band _ m u
    have h2 := (b.band _ (m.flip c.valid) (u.turn c.valid)).1
    change s.lo ≤ a.depth (A.End x) at h2
    have bot : s.lo < peak a d := by have := q.2; omega
    have top := c.top u q
    exact ⟨Nat.lt_of_lt_of_le bot top,c.ascend sub ⟨x,h,q⟩ bot
      (by unfold roof; have := q.1; omega)⟩
  rcases slopes a c.bfs d with l|r|f
  · exact .inl (fromDown d p l)
  · exact .inl (fromDown _ (p.turn c.valid) r)
  · have e1 := c.flat pd f
    have e2 := e1.high a
    have := b.band _ int pd
    have := f.1
    by_cases low : s.lo < peak a d
    · have z := c.around b sub p int f low
      have eq : peak a d = roof s e := by unfold roof; omega
      exact .inl ⟨by omega,eq ▸ z⟩
    · exact .inr ⟨by omega,e1⟩

end Cycle
end Planar.QCircuit.Layout
