module

public import Diameter.StripeSearch

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit Planar.QCircuit.Layout

variable {V D F : Type} {n h f k t i j l : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {P : F → Prop} {p : F → Bool}
  {e : D} {level : V → Nat} {w : F → Nat}

def classify (g : Data V D F n h f) (level : V → Nat) (e : D) (p : F → Bool)
    (w : F → Nat) (k i j : Nat) : Meter (F → Bool) :=
  let u := clusters g level w k i
  let v := clusters g level w k j
  let W := g.faces.weight w
  let x := Slots.pick g.faces (fun z => decide (11*W < 12*u.out.mass z)) (g.face e)
  let y := Slots.pick g.faces (fun z => decide (W < 12*v.out.mass z)) (g.face e)
  let r := if W < 12*v.out.mass y.out then Meter.unit (v.out.group y.out)
    else trim g p (band g level e j u.out v.out x.out) (g.face e) k
  r.add (u.work+v.work+x.work+y.work+3*f+5)

def classifyFee (h f k : Nat) :=
  clusterFee h f k+clusterFee h f k+(4*f+2)+(4*f+2)+3*f+5+trimCost f h k

theorem classify_spec (S : A.Sphere face n h f) (cap : Separator.Fits n h f k)
    (tri : A.Tri) (lev : ∀ x, level x = a.depth x)
    (cy : Cycle a face P e) (bal : Balanced S.faces w 4 P)
    (pos : 0 < S.faces.weight w) (f0 : ∀ v, p v = true ↔ P v)
    (around : Around a S.darts t l i j) (hl : Giant a face S.faces w i)
    (hr : ¬Giant a face S.faces w j) :
    let z := classify (data S) level e p w k i j
    Short S w (10*t+2) (color z.out) ∧ z.work ≤ classifyFee h f k := by
  let u := clusters (data S) level w k i
  let v := clusters (data S) level w k j
  let W := S.faces.weight w
  let x := Slots.pick S.faces (fun z => decide (11*W < 12*u.out.mass z)) (face e)
  let y := Slots.pick S.faces (fun z => decide (W < 12*v.out.mass z)) (face e)
  obtain ⟨lo,lc⟩ := clusters_spec S cap lev w i
  obtain ⟨hi,hc⟩ := clusters_spec S cap lev w j
  let r := if W < 12*v.out.mass y.out then Meter.unit (v.out.group y.out)
    else trim (data S) p (band (data S) level e j u.out v.out x.out) (face e) k
  suffices s : Short S w (10*t+2) (color r.out) ∧ r.work ≤ trimCost f h k from
    ⟨s.1,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add lc hc) _) _) _) _) s.2⟩
  unfold r
  split
  next big =>
    have eq : color (v.out.group y.out) = Ice a face j y.out :=
      funext fun z => propext (hi.group _ _)
    rw [show (Meter.unit (v.out.group y.out)).out = v.out.group y.out from rfl,eq]
    refine ⟨large_component S tri cy.bfs pos around hr ?_,?_⟩
    · exact (hi.mass y.out) ▸ big
    unfold Meter.unit trimCost; dsimp only; omega
  next small =>
    apply narrow S cap tri lev cy bal pos f0 around lo hi
    · obtain ⟨a,good⟩ := hl
      have q : 11*W < 12*u.out.mass a := by
        change 11*W < 12*(clusters (data S) level w k i).out.mass a
        rw [lo.mass]; exact good
      have b : 11*W < 12*u.out.mass x.out :=
        of_decide_eq_true (Slots.picked S.faces (fun z => decide (11*W < 12*u.out.mass z))
          (face e) ⟨a,decide_eq_true q⟩)
      exact (lo.mass x.out) ▸ b
    intro z
    apply Nat.le_of_not_gt
    intro bad
    have b : W < 12*v.out.mass z := by
      change W < 12*(clusters (data S) level w k j).out.mass z
      rw [hi.mass]; exact bad
    exact small (of_decide_eq_true (Slots.picked S.faces (fun z => decide (W < 12*v.out.mass z))
      (face e) ⟨z,decide_eq_true b⟩))

def shorten (g : Data V D F n h f) (level : V → Nat) (e : D) (p : F → Bool)
    (w : F → Nat) (k : Nat) :=
  let l := pivot g level w k
  let b := pair g level (side h) l.out
  (classify g level e p w k b.out.1 b.out.2).add (l.work+b.work+4)

def shortenCost (n h f k : Nat) :=
  pivotFee h f k+pairFee n h k+4+classifyFee h f k

theorem shorten_spec (S : A.Sphere face n h f) (cap : Separator.Fits n h f k)
    (tri : A.Tri) (simple : A.Loopless) (lev : ∀ x, level x = a.depth x)
    (cy : Cycle a face P e) (bal : Balanced S.faces w 4 P)
    (pos : 0 < S.faces.weight w) (f0 : ∀ v, p v = true ↔ P v) :
    let z := shorten (data S) level e p w k
    Short S w (10*side h+2) (color z.out) ∧ z.work ≤ shortenCost n h f k := by
  obtain ⟨small,left,right,l⟩ := pivot_spec S cap lev w pos
  obtain ⟨around,c⟩ := pair_spec S cap simple lev small (side_bounds _).1 (side_bounds h).2.1
  obtain ⟨ans,b⟩ := classify_spec S cap tri lev cy bal pos f0 around
    (left _ around.before) (right _ around.after)
  exact ⟨ans,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add l c) _) b⟩

end Diameter.Separator
