module

public import Diameter.TopNames

@[expose] public section

/-!
# Explicit weight names within a compact region

The cost of a column search depends on the size of the compact graph.
The packing pass uses the real vertices as sources.
-/

namespace Diameter.Opening.Compact

open Planar.QCircuit Names

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k : Nat} {o : Origin G} {p : u.p.F} {δ : o.Point → o.Point → Int}

variable (q : Compact u face n o k)
  (l : Panel q.r o p k) {c : Cuts l.sites.b m}

def column (i : Fin l.sites.b) := q.toward (Live.port (l.sites.ix.val i))

def direct (c : Cuts l.sites.b m) : Meter (Sheets (Live o u) m) :=
  let s := Slots.store (Index.fin l.sites.b) (q.column l)
  let get := Slots.atKey (Index.fin l.sites.b) s.out
  (combine q.vs.ix c fun i =>
    plain (fun x j => ⟨q.read (get (c.col i j)) x,14⟩) (c.len i)).add (s.work+3)

noncomputable def directPrice (m : Nat) :=
  2+(Seeded.cost u.p.h (Live.cap u) k+4)*l.sites.b+3 +
    totalFee q.vs.n m 1 (plainCost 1 14) 14 1 k

theorem direct_spec (S : G.Sphere face n h f) (faith : o.Exact)
    (metric : Realizes o.original δ) (room : u.p.h+Live.cap u < 2^k)
    (big : Cuts.Aligned l.place 1 c) :
    let r := q.direct l c
    Full c (fun x i => δ (Live.place x) (l.source i)) 1 r.out ∧
      r.work ≤ q.directPrice l m := by
  let I := Index.fin l.sites.b
  let s := Slots.store I (q.column l)
  have yes := q.solve S faith (fun x y => ⟨_,(metric x y).1⟩) room
  have cols (i : Fin l.sites.b) (x : Live o u) :
      q.read (Slots.atKey I s.out i) x = δ (Live.place x) (l.source i) := by
    dsimp only [s]
    rw [Slots.load]
    have d := (yes (Live.port (l.sites.ix.val i))).1 x
    rw [Live.here] at d
    exact d.agree (metric _ _)
  have cap : q.vs.n < 2^k := by have := q.order;omega
  let w := fun (x : Live o u) i => δ (Live.place x) (l.source i)
  let a (i : Fin m) := plain (fun (x : Live o u) j =>
    ⟨q.read (Slots.atKey I s.out (c.col i j)) x,14⟩) (c.len i)
  have r (i) : Valid (a i) q.vs.ix (c.len i) (row c w i) (plainCost 1 14) 14 :=
    plain_spec (f:=row c w i) (r:=fun x j => ⟨q.read (Slots.atKey I s.out (c.col i j)) x,14⟩)
      (fun x j _ => ⟨cols (c.col i j) x,Nat.le_refl 14⟩) (c.pos_len i) q.vs.ix
      (Cuts.width big (by decide) i)
  obtain ⟨right,e⟩ := combine_spec (a:=a) (c:=c) (f:=w) cap (Cuts.width big (by decide)) r
    (fun i => Names.singleton (Cuts.width big (by decide) i))
  exact ⟨right,Nat.add_le_add
    (Nat.add_le_add_right (Slots.cost (g:=q.column l) I (fun i => (yes (Live.port (l.sites.ix.val i))).2)) _) e⟩

end Diameter.Opening.Compact
