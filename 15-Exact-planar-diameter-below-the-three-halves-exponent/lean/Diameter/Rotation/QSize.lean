module

public import Diameter.Rotation.QBandFit
public import Diameter.Rotation.QBins

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f i j k t : Nat}
  {a : A.Tree} {s : Stripe a face} {P Q : F → Prop} {d e u : D}

theorem Cycle.count (c : Cycle a face P e) (I : Index D h) (k : Nat) :
    I.count (fun d => A.Cross face P d ∧ Down a k d) ≤ 2 := by
  by_cases hit : stepsAt a face P k
  · obtain ⟨x,m,l⟩ := hit
    obtain ⟨y,z,r,ne⟩ := l.partner c.valid I a c.bfs m
    refine I.cover (ys:=[x,y]) ?_
    rintro d ⟨p,q⟩
    rcases c.two l m r z ne q p with rfl|rfl <;> simp
  · exact Nat.le_trans (I.cover (ys:=[]) (fun d g => False.elim (hit ⟨d,g⟩))) (Nat.zero_le _)

def Slope (s : Stripe a face) (P : F → Prop) (d : D) :=
  ∃ k, s.lo < k ∧ k ≤ s.hi ∧ A.Cross face P d ∧ Down a k d

theorem Cycle.slope_count (c : Cycle a face P e) (I : Index D h) (s : Stripe a face) :
    I.count (Slope s P) ≤ 2*(s.hi-s.lo) :=
  I.range (R:=fun k d => A.Cross face P d ∧ Down a k d)
    (fun _ h => h) (c.count I)

theorem Stripe.Sub.slope (sub : s.Sub P Q) (b : Fits s P e) (ok : A.Valid face)
    (hit : A.Cross face Q d) (down : Down a k d) : Slope s P d := by
  obtain ⟨ins,p⟩ := sub.down hit down
  have l := (b.band _ (ins.flip ok) (p.turn ok)).1
  change s.lo ≤ a.depth (A.End d) at l
  have r := (b.band _ ins p).2
  obtain ⟨u,v⟩ := down
  exact ⟨k,by omega,by omega,p,u,v⟩

theorem Cycle.cover (c : Cycle a face P e) (b : Fits s P e) (sub : s.Sub P Q)
    (hit : A.Cross face Q d) :
    Horizontal a s.lo d ∨ Horizontal a s.hi d ∨ A.Edge d e ∨
      Slope s P d ∨ Slope s P (A.rev d) := by
  by_cases t : s.Internal d
  · rcases slopes a c.bfs d with u|v|r
    · exact .inr (.inr (.inr (.inl (sub.slope b c.valid hit u))))
    · exact .inr (.inr (.inr (.inr (sub.slope b c.valid (hit.turn c.valid) v))))
    · exact .inr (.inr (.inl (c.flat (sub.interior hit t) r)))
  · rcases sub.rim hit t with l|r
    · exact .inl l
    · exact .inr (.inl r)

theorem Cycle.length (c : Cycle a face P e) (b : Fits s P e) (sub : s.Sub P Q)
    (I : Index D h) :
    I.count (A.Cross face Q) ≤ I.count (Horizontal a s.lo) + I.count (Horizontal a s.hi)
      + 2 + 4*(s.hi-s.lo) := by
  let u := Horizontal a s.lo
  let v := Horizontal a s.hi
  let r := fun d => A.Edge d e
  let l := Slope s P
  let y := fun d => l (A.rev d)
  have h0 := I.many (P:=A.Cross face Q) (Q:=u) (R:=fun d => v d ∨ r d ∨ l d ∨ y d)
    (fun _ q => c.cover b sub q)
  have h1 := I.many (P:=fun d => v d ∨ r d ∨ l d ∨ y d) (Q:=v)
    (R:=fun d => r d ∨ l d ∨ y d) (fun _ q => q)
  have h2 := I.many (P:=fun d => r d ∨ l d ∨ y d) (Q:=r)
    (R:=fun d => l d ∨ y d) (fun _ q => q)
  have h3 := I.many (P:=fun d => l d ∨ y d) (Q:=l) (R:=y) (fun _ q => q)
  have a1 : I.count r ≤ 2 := by
    apply I.cover (ys:=[e,A.rev e])
    rintro d (h|h) <;> simp [h]
  have a2 : I.count l ≤ 2*(s.hi-s.lo) := c.slope_count I s
  have a3 : I.count y = I.count l := I.bij l (g:=A.rev)
    (fun x y eq => by rw [←a.dual x,←a.dual y,eq])
  change _ ≤ I.count u + I.count v + 2 + 4*(s.hi-s.lo)
  omega

theorem cheap_after (a : A.Tree) (I : Index D h) (i : Nat)
    (pos : 0 < t) (size : h ≤ t*t) :
    ∃ j, i ≤ j ∧ j < i+t ∧ I.count (Horizontal a j) ≤ t :=
  I.cheap (R:=Horizontal a) (fun _ _ _ p q => p.1.symm.trans q.1) _ pos size

def Loopless (A : Layout V D) := ∀ d, A.vertex d ≠ A.End d

theorem cheap_before (a : A.Tree) (ok : A.Loopless) (I : Index D h) (i : Nat)
    (pos : 0 < t) (size : h ≤ t*t) :
    ∃ j, j ≤ i ∧ i < j+t ∧ I.count (Horizontal a j) ≤ t := by
  by_cases big : t ≤ i
  · obtain ⟨j,l,r,hit⟩ := cheap_after a I (i+1-t) pos size
    exact ⟨j,by omega,by omega,hit⟩
  · have root {x : V} (z : a.depth x = 0) : x = a.root :=
      Classical.byContradiction fun h => Nat.ne_of_lt (a.positive h) z.symm
    have low : I.count (Horizontal a 0) = 0 :=
      I.zero _ (fun d f => ok d ((root f.1).trans (root f.2).symm))
    exact ⟨0,by omega,by omega,by omega⟩

end Planar.QCircuit.Layout
