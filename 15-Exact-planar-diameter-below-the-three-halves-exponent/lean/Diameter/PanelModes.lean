module

public import Diameter.AllPanels

@[expose] public section

/-!
# The top and middle calls

At the top, the query domain is the whole original vertex set. Only
real occurrences in the child region issue queries. At a middle level
both the query domain and the source list are local.
-/

namespace Diameter.Opening

open Planar.QCircuit

variable {X Y F : Type} {G : Layout X Y} {u v : Patch G} {face : Y → F}
  {n h f k A z t m : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {ht : X → Nat} {a : Sizes} {bonus : Reward o.Point}

abbrev Mode (o : Origin G) (k : Nat) := Option (Supply o.Point k)

def Allowed (a : Sizes) (z t : Nat) (u : Patch G) : Mode o k → Prop
  | none => a.T = 1 ∧ u.p.h+Live.cap u < 2^k
  | some b => b.Valid o.original a.H z t ∧
      ∀ x : o.Point, u.marked x.val → Tiny.terminal b.xs x

namespace Compact

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (q : Compact u face n o k) (a : Sizes) (clear : Clear a n h f k)
  (bonus : Reward o.Point) (v : Patch G)
  (b : Mode o k) (s : Packet q.r o k)

def process [Inhabited o.Point] : Meter (Records o.Point) :=
  match b with
  | none => s.l.call S tri ok a clear q.vs.ix id (q.direct s.l) bonus v Live.place
  | some y => s.l.call S tri ok a clear q.vs.ix Live.place (s.l.topNames a y) bonus v id

noncomputable def price (z t : Nat) : Nat → Nat :=
  match b with
  | none => q.directPrice s.l
  | some y => fun m => s.l.topPrice a y m z t

variable {a v bonus b}

theorem process_spec [Inhabited o.Point] (data : Costs o δ bonus a ht n h)
    (fits : Fits a k h v.p.h A) (legal : Allowed a z t u b) :
    let w := q.process S tri ok a clear bonus v b s
    Records.Valid (score δ bonus) w.out (coversPanel o q.r s.p v) ∧
      s.l.WithPrice a v q.vs.n A (q.price a b s z t) w.work ∧ w.out.length ≤ q.vs.n := by
  cases b with
  | none =>
    obtain ⟨one,cap⟩ := legal
    apply s.l.call_spec S tri ok clear q.vs.ix id (q.direct s.l) v data fits
      (src:=Live.place) (fun _ => rfl)
    intro m c align
    rw [one] at align
    have e : a.R = 1 := by simp [Sizes.R,types,one]
    rw [e]
    exact q.direct_spec s.l S data.faith data.metric cap align
  | some y =>
    obtain ⟨small,all⟩ := legal
    apply s.l.call_spec S tri ok clear q.vs.ix Live.place (s.l.topNames a y) v
      data fits (src:=id) (fun _ => rfl)
    have goal (i) : Tiny.terminal y.xs (s.l.source i) := by
      let j := s.l.sites.ix.val i
      have e : u.p.region.hole (u.p.face j.val) := by rw [j.property.1];exact s.live
      exact all _ ⟨_,e,rfl⟩
    intro m c align
    exact s.l.topNames_spec a y S data.metric data.pos data.bound data.grade data.faith
      small goal align (fits 0 (Nat.zero_le _) 0 (Nat.zero_le _)).width

end Compact
end Diameter.Opening
