module

public import Diameter.Rotation.QThrust

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f k : Nat}
  {a : A.Tree} {s : Stripe a face} {P Q R : F → Prop} {d e u : D} {x y : F}

def high (a : A.Tree) (k : Nat) (w : V) := k ≤ a.depth w

theorem Down.high (z : Down a k d) : A.Cut (Layout.high a k) d := by
  obtain ⟨p,q⟩ := z
  intro eq
  have h : k ≤ a.depth (A.End d) := Eq.mp eq (show k ≤ _ from Nat.le_of_eq p.symm)
  omega

theorem descent_or_reverse (a : A.Tree) (bfs : a.Shallow (fun _ => True))
    (p : A.Cut (high a k) d) : Down a k d ∨ Down a k (A.rev d) := by
  have u := bfs d trivial
  have v := bfs (A.rev d) trivial
  have eq : A.End (A.rev d) = A.vertex d := by rw [End,a.dual]
  rw [eq] at v
  unfold Down
  rw [eq]
  change a.depth (A.End d) ≤ _ at v
  have diff : k ≤ a.depth (A.vertex d) ↔ ¬ k ≤ a.depth (A.End d) := p.diff
  change _ ∨ (a.depth (A.End d) = k ∧ _)
  omega

theorem Down.partner (ok : A.Valid face) (I : Index D h) (a : A.Tree)
    (bfs : a.Shallow (fun _ => True)) (z : Down a k d) (p : A.Cross face R d) :
    ∃ u, A.Cross face R u ∧ Down a k u ∧ d ≠ u := by
  obtain ⟨e,hit,q,ne⟩ := another (P:=Layout.high a k) ok I z.high p
  rcases descent_or_reverse a bfs hit with f|f
  · exact ⟨e,q,f,fun eq => ne (.inl eq.symm)⟩
  · exact ⟨_,q.turn ok,f,fun eq => ne (.inr (by rw [eq,ok.dual]))⟩

theorem Cycle.meet (c : Cycle a face P e) (b : Fits s P e) (I : Index D h)
    (u : s.Sub P R) (v : s.Sub P Q)
    (cx : ∃ d, s.Internal d ∧ A.Cross face R d)
    (cy : ∃ d, s.Internal d ∧ A.Cross face Q d) :
    ∃ d, A.Cross face R d ∧ A.Cross face Q d := by
  obtain ⟨x,ix,hx⟩ := cx
  obtain ⟨y,iy,hy⟩ := cy
  rcases c.anchor b u hx ix with ⟨lt,p⟩|⟨eq,p⟩ <;>
    rcases c.anchor b v hy iy with ⟨lt',q⟩|⟨eq',q⟩
  · obtain ⟨d,hd,dd⟩ := p
    obtain ⟨z,hz,dz⟩ := q
    obtain ⟨w,hw,dw,ne⟩ := dd.partner c.valid I a c.bfs hd
    rcases c.two dd (u.down hd dd).2 dw (u.down hw dw).2 ne dz (v.down hz dz).2 with rfl|rfl
    · exact ⟨_,hd,hz⟩
    · exact ⟨_,hw,hz⟩
  · omega
  · omega
  · have t := p.trans c.valid (q.flip c.valid)
    rcases t with rfl|rfl
    · exact ⟨_,hx,hy⟩
    · exact ⟨_,hx,hy.turn c.valid⟩

def residue (P Q : F → Prop) (v : F) := P v ≠ Q v

theorem Stripe.Sub.remains (u : s.Sub P R) : s.Sub P (residue (s.trim P) R) := by
  intro d h same
  have t : R (face d) = R (face (A.rev d)) :=
    Classical.byContradiction (fun e => u d e same)
  exact h (by unfold residue; rw [same,t])

theorem Stripe.Sub.disjoint (u : s.Sub P R) (d) (hit : A.Cross face R d) :
    ¬ A.Cross face (residue (s.trim P) R) d := by
  have y : (s.trim P) (face d) ↔ ¬(s.trim P) (face (A.rev d)) :=
    Cut.diff (A:=A.mirror face) (u d hit)
  have z : R (face d) ↔ ¬ R (face (A.rev d)) := Cut.diff (A:=A.mirror face) hit
  intro bad
  apply bad
  unfold residue
  rw [propext y,propext z]
  exact propext ⟨fun a e => a (by rw [e]),fun a e =>
    a (by have h : (¬¬ s.trim P (face (A.rev d))) = (¬¬ R (face (A.rev d))) := by rw [e]
          simpa using h)⟩

/-- One bond whose labels agree with the whole fundamental cycle
    throughout the central region. -/
theorem Cycle.trim (c : Cycle a face P e) (b : Fits s P e) (G : A.Sphere face n h f)
    (hx : s.core x) (hy : s.core y) (p : P x) (q : ¬P y) :
    ∃ B, (A.mirror face).Bond B ∧ s.Sub P B ∧ ∀ v, s.core v → B v = P v := by
  obtain ⟨B,w,u,v,k⟩ := subbond (P:=s.trim P) G.toValid.mirror (x:=x) (y:=y)
    ⟨hx,p⟩ (fun e => q e.2)
  have sub : s.Sub P B := k
  let R := residue (s.trim P) B
  have yes : s.trim P x := ⟨hx,p⟩
  have no : ¬R x := fun ne => ne (propext ⟨fun _ => u,fun _ => yes⟩)
  refine ⟨_,w,sub,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro ne
  have diff : R a := by
    intro eq
    exact ne (by simpa only [Stripe.trim,ha,true_and] using eq.symm)
  obtain ⟨d,l,r⟩ := c.meet b G.darts sub sub.remains (s.core_transition G hx hy u v)
    (s.core_transition G ha hx diff no)
  exact sub.disjoint d l r

end Planar.QCircuit.Layout
