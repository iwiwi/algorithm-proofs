module

public import Diameter.BalanceSearch

@[expose] public section

/-!
# Weighted short cycles without a separator oracle

The solver reads vertex, reversal, rotation and face arrays, the
indexed lists, and one weight per face. It computes two colors of
the faces. The crossing darts form a short dual bond.
-/

namespace Diameter.Separator

open Planar.QCircuit PathOrder

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {w : F → Nat} [DecidableEq D] [Inhabited V] [Inhabited D]

def solve (g : Data V D F n h f) (s : D) (w : F → Nat) (k : Nat) : Meter (F → Bool) :=
  let a := breadth g s k
  let r := tour g.darts (walk g.A a.out) s
  let z := sample g.darts g.faces g.face
  let t := Buckets.partials g.faces (fun x => r.out (z.out x)) w h
  let W := g.faces.weight w
  let e := Slots.pick g.darts (eligible g.A.rev a.out r.out t.out W) s
  let p := under g.A.rev r.out z.out e.out
  (shorten g a.out.height e.out p w k).add
    (a.work+r.work+z.work+t.work+2*f+e.work+7)

def cost (n h f k : Nat) :=
  breadthCost n h k+tourFee h k+sampleFee h f k+(Buckets.fee f h k+5*h+3)+
    2*f+(4*h+2)+7+shortenCost n h f k

theorem solve_spec (S : A.Sphere face n h f) (s : D) (cap : n+h+f+2 < 2^k)
    (tri : A.Tri) (simple : A.Loopless) (pos : 0 < S.faces.weight w)
    (small : ∀ x, 4*w x ≤ S.faces.weight w) :
    let z := solve (data S) s w k
    Layout.Short S w (10*Layout.side h+2) (color z.out) ∧ z.work ≤ cost n h f k := by
  let t := breadth (data S) s k
  let r := tour S.darts (walk A t.out) s
  let z := sample S.darts S.faces face
  obtain ⟨⟨a,view⟩,c⟩ := breadth_spec S s (k:=k) (by omega)
  obtain ⟨b,root,pair⟩ := Layout.coTree S a (face s)
  obtain ⟨eq,ct⟩ := tour_spec S.mirror b s (walk_eq S.toValid pair view) (k:=k) (by omega)
  have rank_eq : r.out = rank b s := eq
  obtain ⟨rep,cs⟩ := sample_spec S (k:=k) (by omega)
  have less (x : F) : r.out (z.out x) < h := by
    rw [rank_eq]
    exact offset_small S.darts (full S.mirror b _ _)
  obtain ⟨prefixes,cp⟩ := Buckets.partials_spec S.faces less w (k:=k) (by omega)
  let T := Buckets.partials S.faces (fun x => r.out (z.out x)) w h
  have u : Ranked S w b s z.out r.out T.out := ⟨root.symm,rep,rank_eq,prefixes⟩
  obtain ⟨cycle,bal⟩ := u.good pair view tri simple pos small
  obtain ⟨answer,bill⟩ := shorten_spec S (k:=k) ⟨by omega,by omega⟩ tri simple view.levels
    cycle bal pos (p:=under A.rev r.out z.out _) (fun _ => Iff.rfl)
  refine ⟨answer,?_⟩
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c ct) cs) cp) _) _) _) bill

end Diameter.Separator
