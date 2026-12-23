module

public import Diameter.CompactPowers

@[expose] public section

/-!
# All costs for one call

The width saving uses the number of full positions on the rim, even
if the list of genuine sites has omissions. Empty calls can use zero
for all three recorded counts.
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Opening.Panel

variable {B k n h f z t A i : Nat} {a : Sizes}
  {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {u v : Patch G} {o : Origin G} {y : Supply o.Point k}

structure TermSize (B W z t : Nat) (y : Supply o.Point k) : Prop where
  count : Power B y.v (E+5000)
  pieces : Power B y.xs.length (E-14*Q+5000)
  patch : Power B z (14*Q)
  ports : Power B t (7*Q+5000)
  radius : Power B y.R (radiusPower B W)

theorem TermSize.range {W : Nat} (e : TermSize B W z t y) (b : Base B k) :
    Power B y.R (41*Q) := by
  apply e.radius.lift b.two
  scale_cases B W <;> decide

variable (base : Base B k) (S : G.Sphere face n h f) (size : MapSize B n h f)
  (amp : Magnitudes B a) (q : Compact u face n o k)

include base S size amp

theorem Wide.limits (w : Wide B a) (region : PatchSize B (half-4*Q+loss B a.W+5000) u)
    (data : TermSize B a.W z t y) (classes : Power B A (1680*Q+6000)) :
    q.Limits a v (some y) A z t (B^(E+half-11*Q+3*loss B a.W+40000)) := by
  power_setup base
  intro s x h
  obtain ⟨m,j,N,m₀,j₀,_,_,targets,h⟩ := h
  let l := s.l
  have rim : Power B l.rim.m (half-4*Q+loss B a.W+5000) := region.marks.down (l.rim.marks s.live)
  have sites : Power B l.sites.b (half-4*Q+loss B a.W+5000) := region.marks.down s.bound
  have num : Power B m (half-159*Q+loss B a.W+5002) := by
    rw [w.width] at m₀
    apply Power.down _ m₀
    scale_cases B a.W <;> closed_cost
  have micro : Power B j (half-11*Q+3*loss B a.W+5002) := by
    rw [w.micro] at j₀
    apply Power.down _ j₀
    scale_cases B a.W <;> closed_cost
  have rows := ((size.arcs S v).down targets).lift (d:=E+5000) base.two (by decide)
  have := w.prepare base S size l amp sites num micro rows classes
  have := w.one base num
  have := (size.arcs S u).down q.order
  have wide : Power B a.T (155*Q) := Nat.le_of_eq w.width
  have top : Power B (l.topPrice a y m z t) (E+half-11*Q+3*loss B a.W+27000) :=
    global_bound (U:=widthFee a) base data.count data.pieces data.patch data.ports data.radius wide
      (w.names base) sites num
  obtain ⟨target,bins⟩ := misc base S size l v
  refine Nat.le_trans h ?_
  change Power B (l.callPrice a v q.vs.n m j N A (fun m => l.topPrice a y m z t)) _
  unfold callPrice runPrice
  scale_cases B a.W <;> closed_cost

def middleExp (i : Nat) := max (E+Q+6200) (3*i+2*Q+500)

theorem Narrow.limits (w : Narrow a) (region : PatchSize B i u)
    (parent : Power B v.p.h (2*i+2*Q)) (threshold : Power B a.D (2*i+2*Q+1)) :
    q.Limits a v none 1 0 0 (B^(middleExp i+300)) := by
  power_setup base
  intro s x h
  obtain ⟨m,j,N,_,_,m₀,j₀,targets,h⟩ := h
  let l := s.l
  have sites : Power B l.sites.b i := region.marks.down s.bound
  have num := sites.down m₀
  have := w.prepare base S size l amp region.lo region.hi sites num (sites.down j₀)
    (parent.down targets) threshold
  have := w.one base (Nat.le_trans region.hi (by decide)) num
  have := region.region.down q.order
  have := explicit base region q l sites num
  obtain ⟨target,bins⟩ := misc base S size l v
  refine Nat.le_trans h ?_
  change Power B (l.callPrice a v q.vs.n m j N 1 (q.directPrice l)) _
  unfold callPrice runPrice middleExp
  apply Power.lift
  · power_count
  · assumption
  simp only [Diameter.Analysis.left,Nat.max_le,Nat.reduceAdd]
  repeat' apply And.intro
  all_goals first | apply Nat.le_trans _ (Nat.le_max_left ..); decide | apply Nat.le_trans _ (Nat.le_max_right ..); omega

end Diameter.Analysis
