module

public import RangeLIS.Execution
public import RangeLIS.FastBounds

@[expose] public section

/-!
Packet dimensions and the cost of all collisions across the search windows.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {sched : Schedule}
variable {H n u a b c d : Nat}

theorem divSpan (a : Nat) (p : 0 < b) : a+1 ≤ (a/b+1)*b := by
  rw [Nat.mul_comm]
  exact Nat.lt_mul_div_succ a p

theorem divLimit (p : 0 < b) (l : a ≤ c*b) : a/b ≤ c :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self ..) l) p

theorem groups (sched : Schedule) (H : Nat) :
    levelCount H (tuning sched H).u ≤ 2*(wideLimit sched H+2) :=
  wide_groups sched H

theorem collisionBound (sched : Schedule) (H : Nat) :
    (tuning sched H).rounds H ≤ 32*packetBase sched H+1 := by
  let B := packetBase sched H
  have h : H+1 ≤ B * (tuning sched H).m := by
    rw [Nat.mul_comm]
    exact divSpan _ (show 0 < B by have : 4 ≤ B := packetBase_four sched H; omega)
  have e : sortHeight H ≤ 32*B*(tuning sched H).m := by
    rw [Nat.mul_assoc,sortHeight,rankDigits]
    omega
  exact Nat.succ_le_succ (divLimit (Nat.succ_pos _) e)

theorem windowCount (sched : Schedule) (hp : 0 < H) :
    levelCount (tuning sched H).k (tuning sched H).D ≤ 3*(wideLimit sched H+2)+1 := by
  let t := tuning sched H
  let B := packetBase sched H
  let m := wideLimit sched H
  let P := m+2
  have mp : 2 ≤ m := wideTwo sched H
  have big : 4 ≤ B := packetBase_four sched H
  have small : B ≤ P := baseSmall sched H
  have h : H+1 ≤ B*(B*t.D) := by
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact divSpan _ (Nat.mul_pos (by omega) (by omega))
  have bound : H/m ≤ 2*(P*t.D) := by
    apply divLimit (by omega)
    rw [Nat.mul_comm _ m,←Nat.mul_assoc]
    exact Nat.le_trans (by omega : H ≤ B*(B*t.D)) (Nat.mul_le_mul (by unfold P at small; omega)
      (Nat.mul_le_mul_right _ small))
  have one : P ≤ P*t.D := Nat.le_mul_of_pos_right _ (tuned sched hp).levels
  have e : t.k ≤ 3*P*t.D := by
    change H/m+m/2+1 ≤ _
    rw [Nat.mul_assoc]
    unfold P at *
    omega
  exact Nat.succ_le_succ (divLimit (tuned sched hp).levels e)

theorem focusBound (sched : Schedule) (hp : 0 < H) :
    focusCost H (tuning sched H) ≤ 8000*(wideLimit sched H+2)^2 := by
  let t := tuning sched H
  let P := wideLimit sched H + 2
  let u := levelCount H t.u
  let z := frameTime H t.u u (t.decisions H)
  let c := levelCount t.k t.D
  have pos : 1 ≤ P := Nat.succ_pos _
  have k : u ≤ 2*P := groups sched H
  have bound : z+1 ≤ 1700*P := by
    have : t.rounds H ≤ 32*P+1 := Nat.le_trans (collisionBound sched H)
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (baseSmall sched H)))
    unfold z frameTime Tuning.decisions exactTime rankDigits
    unfold u at *
    omega
  have v : c ≤ 3*P+1 := windowCount sched hp
  have h := Nat.mul_le_mul bound (show c ≤ 4*P by omega)
  rw [show 1700*P*(4*P) = 6800*P^2 by rw [Nat.pow_two,show 6800=1700*4 by decide]; ac_rfl] at h
  have := Nat.le_self_pow (by decide : 2 ≠ 0) P
  change u + ((z+1)*c+1) ≤ 8000*P^2
  omega

theorem evaluateBound (sched : Schedule) (H : Nat) :
    levelCount H (tuning sched H).u + evaluateCost H (tuning sched H).u ≤
      8*(wideLimit sched H+2)^2 := by
  have := groups sched H
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (wideLimit sched H+2)
  unfold evaluateCost
  omega

theorem raceBound (sched : Schedule) (hp : 0 < H) (n : Nat) :
    raceTime H (tuning sched H) n + 8100*(wideLimit sched H+2)^2 ≤
      8200*(wideLimit sched H+2)^2*width n := by
  have : 0 < (wideLimit sched H+2)^2 := Nat.pow_pos (by omega)
  induction n with
  | zero => rw [raceTime,width_zero,Nat.mul_one]; omega
  | succ n ih =>
    have := focusBound sched hp
    have := evaluateBound sched H
    simp only [raceTime,width_next,Nat.mul_add]
    omega

theorem tourBound (sched : Schedule) (hp : 0 < H) :
    pairTime H (tuning sched H)+1 ≤ 8200*(wideLimit sched H+2)^2 * width (wideLimit sched H) := by
  have len : level (tuning sched H).k H+1 ≤ wideLimit sched H := knob_levels (.wide sched) hp
  have bound := Nat.le_trans (raceBound sched hp _) (Nat.mul_le_mul_left _ (width_mono len))
  have := evaluateBound sched H
  have : 0 < (wideLimit sched H+2)^2 := Nat.pow_pos (by omega)
  unfold pairTime gainTime tourCost
  omega

theorem queryProduct (sched : Schedule) (hp : 0 < H) :
    (askFactors sched H).Bound 0 4 1 33000 (askTime H (tuning sched H)+1) := by
  let f := askFactors sched H
  have cnt := (f.second.byLeft 2).sub (groups sched H)
  have pair := ((f.second.square.byLeft 8200).mul f.third).sub (tourBound sched hp)
  have nested := cnt.mul ((cnt.mul pair).add 1)
  have joint := ((f.fixed 0).plus nested).add 1
  exact joint.pad (by decide) (by decide) (by decide) (by decide)

end RangeLIS.Blocks

namespace RangeLIS

/-- Charged worst-case time factor for one independent query.
For the star schedule it is one plus the number of iterated
logarithms. A limited schedule has a constant bound. -/
def packetFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let raw := (m+2)^5 * 2^m
  Schedule.casesOn (motive := fun _ => Nat) s raw (logStar H+1) (fun _ => raw)

end RangeLIS

namespace RangeLIS.Blocks

open Fast

variable {sched : Schedule} {n j v : Nat}

theorem starWindows (H : Nat) :
    (wideLimit .star H+2)^5 * width (wideLimit .star H) ≤ 131072*(logStar H+1) := by
  let m := wideLimit .star H
  by_cases lo : m ≤ 4
  · have a := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right lo 2) 5) (width_mono lo)
    exact Nat.le_trans a (Nat.le_trans (by decide : (4+2)^5*width 4 ≤ 131072)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have le : 5*m ≤ logN (logStar H) := by simp only [m,wideLimit] at lo ⊢; omega
  have sq : (m+2)^2 ≤ 8*width m := by
    have h := square_fit (m+1)
    rw [width_next,show m+1+1=m+2 by omega] at h
    rw [Nat.pow_two]; omega
  have h : m+2 ≤ width (m+1) := by
    have a : m < width m := Nat.lt_two_pow_self
    rw [width_next]; omega
  have c := Nat.mul_le_mul_right (width m) (Nat.mul_le_mul sq (Nat.pow_le_pow_left h 3))
  rw [←Nat.pow_add,Nat.mul_assoc 8,Nat.mul_assoc 8] at c
  have b := Nat.le_trans (width_mono le) (log_small (logStar H))
  rw [width,width,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,
    show m+(m+1)*3+m = 3+5*m by omega,Nat.pow_add 2 3] at c
  change (m+2)^5*width m ≤ 8*(8*width (5*m)) at c
  exact Nat.le_trans c (by omega)

theorem factorBill (sched : Schedule) (n : Nat) :
    (wideLimit sched (logN n)+2)^5 * width (wideLimit sched (logN n)) ≤
      131072*packetFactor sched n := by
  cases sched with
  | star => exact starWindows _
  | _ => exact Nat.le_mul_of_pos_left _ (by decide)

def askConstant (v : Nat) := (20+33000*v)*131072

theorem queryBill (steps : j ≤ (askTime (logN n) (tuning sched (logN n))+1)*v) :
    askUnits (.wide sched) n j ≤ askConstant v * packetFactor sched n := by
  let H := logN n
  let f := askFactors sched H
  have a := ((queryProduct sched (log_positive n)).byRight v).sub steps
  have all := (((f.fixed 20).plus a).mul f.second).pad (i := 0) (j := 5) (k := 1)
    (m := 20+33000*v) (by decide) (by decide) (by decide) (by simp)
  have bound : askUnits (.wide sched) n j ≤ (20+33000*v)*
      ((wideLimit sched H+2)^5*width (wideLimit sched H)) := by
    simpa only [askUnits,latency,Factors.Bound,f,H,askFactors,Nat.pow_one,Nat.pow_zero,Nat.one_mul] using all
  exact Nat.le_trans bound (by
    rw [askConstant,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (factorBill sched n))

end RangeLIS.Blocks

/-!
Affineness in the split width. This accounts for overlapping intervals and short
or empty clipped sides at every height of the position tree.
-/

namespace RangeLIS.Blocks
open Code

open Fast

namespace Scale

open Fast.Scales

variable {D x y : Nat}

theorem guide (a : Scales D x y) (H k : Nat) :
    Scales D (guideCapacity H k x) (guideCapacity H k y) :=
  (a.left H).right _

theorem stock (a : Scales D x y) (H k u : Nat) :
    Scales D (stockLimit H u k x) (stockLimit H u k y) :=
  let g := guide a H k
  ((g.add a).succ.add a).add ((((((g.add a).right _).add a).add a).add fixed).right _)

theorem object (a : Scales D x y) (H k u : Nat) :
    Scales D (objectLimit H u k x) (objectLimit H u k y) :=
  ((guide a H k).right _).add (((stock a H k u).right _).right _)

theorem leftSlots (a : Scales D x y) (H E u k t : Nat) :
    Scales D (leftExpense H E u k x t) (leftExpense H E u k y t) :=
  (a.right _).add ((a.find H t).add (((a.left H).right _).succ))

theorem library (a : Scales D x y) (H E u t h : Nat) :
    Scales D (libraryBill H E u x t h) (libraryBill H E u y t h) :=
  (((((a.sort _ t).add (a.gather ..)).add (a.gather ..)).add (a.right _)).add fixed).right _

theorem supply (a : Scales D x y) (H E u k : Nat) :
    Scales D (supplyCost H E u k x) (supplyCost H E u k y) :=
  let s := stock a H k u
  ((fixed.add (guide a H k).succ).add (s.books ..)).add (a.succ.add (library s ..))

theorem extract (a : Scales D x y) (H E t : Nat) :
    Scales D (extractBill H E t x) (extractBill H E t y) :=
  let unit := ((((a.sort _ t).add (a.gather ..)).add (a.gather ..)).add (a.right _).succ).succ
  (a.gather ..).add (unit.left _)

theorem finish (a : Scales D x y) (H E : Nat) :
    Scales D (finishRate H E x) (finishRate H E y) :=
  ((a.gather ..).add (a.right _).succ).add a.succ

theorem dispatch (a : Scales D x y) (H : Nat) (t : Tuning) :
    Scales D (dispatchCost H t x) (dispatchCost H t y) :=
  ((leftSlots a H t.D t.u t.k _).add (a.right _).succ).add
    (((supply a H t.D t.u t.k).add (extract (stock a H t.k t.u) ..)).add
      ((finish (guide a H t.k) ..).add ((object a H t.k t.u).right _)))

theorem install (H : Nat) (t : Tuning) :
    Scales D (installation H t D) (installation H t 0) :=
  let w := window (D := D) H t.u
  ((Scales.start.right _).add (Scales.start.right _)).add
    (fixed.add ((w.add w).add (dispatch (band H t.u) H t))).succ

end Scale

def byWidth (H : Nat) (t : Tuning) := 2*installation H t 0+1

theorem installBound (H : Nat) (t : Tuning) (h : Nat) :
    installation H t (width h)+1 ≤ width h * byWidth H t := by
  have w := width_pos h
  have d : installation H t (width h) ≤ (width h+1)*installation H t 0 := Scale.install H t
  have m := Nat.mul_le_mul_right (installation H t 0) (show width h+1 ≤ width h*2 by omega)
  rw [byWidth,Nat.mul_add,←Nat.mul_assoc,Nat.mul_one]
  omega

theorem treeBound (H : Nat) (t : Tuning) (h : Nat) :
    treeTime H t h ≤ (h+1)*(width h*byWidth H t) := by
  induction h with
  | zero => rw [treeTime,Nat.one_mul]; exact installBound ..
  | succ h ih =>
    have a := installBound H t (h+1)
    have eq : width (h+1)*byWidth H t = width h*byWidth H t + width h*byWidth H t := by
      rw [width_next,Nat.add_mul]
    rw [treeTime,Nat.succ_mul (h+1),eq,Nat.mul_add]
    omega

end RangeLIS.Blocks

/-!
Bound the creation of the sample records and jump dictionaries.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H k u n D : Nat}

theorem smallM (s : Schedule) (H : Nat) : (tuning s H).m ≤ (tuning s H).k := by
  have lo := wideTwo s H
  have le : H/packetBase s H ≤ H/wideLimit s H :=
    Nat.div_le_div_left (Nat.le_max_right ..) (by omega)
  change H/packetBase s H+1 ≤ H/wideLimit s H+wideLimit s H/2+1
  omega

theorem smallD (s : Schedule) (H : Nat) : (tuning s H).D ≤ (tuning s H).k := by
  have lo := packetBase_four s H
  apply Nat.le_trans _ (smallM s H)
  exact Nat.succ_le_succ (Nat.div_le_div_left (Nat.le_mul_of_pos_left _ (by omega)) (by omega))

theorem guideSize (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 4 5 0 26 (guideCapacity H k (leftLimit H u 0)) := by
  have w := widthOK (n := n) a
  have h := (buildFactors H u n).first.sub (show H ≤ H+2 by omega)
  exact (h.mul (leftProduct a.span)).mul (w.mul (w.add 1))

theorem stockSize (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 6 6 0 200 (stockLimit H u k (leftLimit H u 0)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have high := f.first.sub (show H+1 ≤ H+2 by omega)
  have name := h.plus (f.first.mul high)
  have g := guideSize (n := n) a
  have l := leftProduct (n := n) a.span
  have cap := (g.plus l).add 1
  have pool := ((((g.plus l).mul name).plus l).plus l).add 2
  exact ((cap.plus l).plus (pool.mul f.second)).pad (by decide) (by decide) (by decide) (by decide)

theorem objectSize (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 8 6 0 278 (objectLimit H u k (leftLimit H u 0)) := by
  have high := (buildFactors H u n).first.sub (show H+1 ≤ H+2 by omega)
  exact ((guideSize a).byRight 3).plus (((stockSize a).mul high).mul high)

theorem catalogSize (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 8 6 0 500000
      (rankSteps (stockLimit H u k (leftLimit H u 0)) (orderTime H) rankDigits (sortHeight H)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have j := (f.first.sub (show H+1 ≤ H+2 by omega)).byLeft 8
  have t := h.byRight rankDigits
  have s := stockSize (n := n) a
  have tree := (f.fixed (rankDigits+1)).plus (s.mul ((t.add 1).byLeft (rankDigits+8)))
  have find := (s.mul (((j.add 1).mul (t.add 1)).add 1)).add 1
  have all := (((sortProduct s).plus tree).plus find).add 1
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem bookSizeBound (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 9 8 0 2170000
      (rightTime H u (stockLimit H u k (leftLimit H u 0)) (guideCapacity H k (leftLimit H u 0))) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have t := f.first.sub (Nat.succ_le_succ a.span)
  have s := stockSize (n := n) a
  have y := f.second.sub (show arity H u ≤ width u from width_mono (Nat.min_le_right ..))
  have w := y.add 1
  have cost := catalogSize (n := n) a
  have grid := (w.mul (((w.mul (cost.add 1)).add 1).add 1)).add 1
  have items := (y.mul (t.add 1)).add 1
  have grow := (s.mul ((items.plus y).add 2)).add 1
  have level := ((grid.plus (sortProduct s)).plus grow).add 1
  have all := (h.plus ((guideSize a).add 1)).plus (h.mul level)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem supplyBound (a : ShapeOK H u k) (le : D ≤ k) :
    (buildFactors H u n).Bound 9 8 0 2400000 (supplyCost H D u k (leftLimit H u 0)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have s := stockSize (n := n) a
  have fan := (widthOK (n := n) a).sub (width_mono le)
  have small := (f.fixed 2).sub (show arity H 1 ≤ 2 from width_mono (Nat.min_le_right ..))
  have fill := (f.second.mul ((h.plus h).add 1)).add 1
  have post := ((fill.plus ((fan.byRight 1).add 1)).add 1).mul h
  have level := ((s.mul ((post.plus h).add 2)).add 1)
  have grow := (s.mul ((((small.byRight 3).add 1).plus small).add 2)).add 1
  have lib := (((((sortProduct s).plus level).plus grow).plus (s.mul h)).add 2).mul h
  have all := (bookSizeBound a).plus (((leftProduct a.span).add 1).plus lib)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem extractProduct (a : ShapeOK H u k) (le : D ≤ k) :
    (buildFactors H u n).Bound 9 8 0 200000
      (extractBill H D (sortHeight H) (stockLimit H u k (leftLimit H u 0))) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have s := stockSize (n := n) a
  have fan := (widthOK (n := n) a).sub (width_mono le)
  have tags := (((fan.byRight 1).add 1).add 1).mul h
  have print := (s.mul ((tags.plus h).add 2)).add 1
  have unit := ((((sortProduct s).plus print).plus ((s.byRight 4).add 1)).plus ((s.mul h).add 1)).add 1
  have all := ((s.byRight 3).add 1).plus (h.mul unit)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem sampleProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 3 2 0 800 (sampleCost H (inspectCost H k)) := by
  let f := buildFactors H u n
  have w := (widthOK (n := n) a).sub
    (width_mono (show level k H ≤ k from Nat.sub_le ..))
  have price := (((f.first.mul f.first).mul w).byLeft 64).sub (price_bound H k H)
  have j := (price.byLeft 3).sub (Nat.le_trans (Nat.le_succ _) (poll_bound H k H))
  have both := (j.plus j).plus ((f.fixed 0).plus j)
  have cost := ((f.first.mul (j.add 1)).plus both).add 1
  exact cost.pad (by decide) (by decide) (by decide) (by decide)

theorem planProduct (a : ShapeOK H u k) (le : D ≤ k) :
    (buildFactors H u n).Bound 4 8 0 4000 (planCost H D u (inspectCost H k) k) := by
  let f := buildFactors H u n
  have w := widthOK (n := n) a
  have fan := w.sub (width_mono le)
  have size := w.sub (width_mono (show level k H ≤ k from Nat.sub_le ..))
  have price := (((f.first.mul f.first).mul size).byLeft 64).sub (price_bound H k H)
  have check := (price.byLeft 3).sub (poll_bound H k H)
  have epochs := (((f.first.mul f.first).mul check).byLeft 4).sub
    (epoch_bound H (inspectCost H k))
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have g := f.first.sub (Nat.succ_le_succ a.group)
  have sample := sampleProduct (n := n) a
  have unit := (f.fixed 0).plus (((sample.add 0).plus h).add 0)
  have visit := w.mul (g.mul (((fan.mul (unit.add 1)).add 1).add 4))
  have samples := ((w.add 1).mul (sample.add 1)).add 1
  have swept := (w.mul ((((visit.plus samples).plus w).plus (w.add 1)).add 3)).add 1
  have digit := (f.second.mul ((w.add 1).add 1)).add 2
  have rows := (w.mul ((h.mul digit).add 1)).add 1
  have all := (((w.mul epochs).add 1).add 1).plus ((rows.plus swept).add 0)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem slotsProduct (a : ShapeOK H u k) (le : D ≤ k) :
    (buildFactors H u n).Bound 8 9 0 150000
      (leftExpense H D u k (leftLimit H u 0) (sortHeight H)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have high := f.first.sub (show H+1 ≤ H+2 by omega)
  have l := leftProduct (n := n) a.span
  have w := widthOK (n := n) a
  have slots := (((sortProduct l).plus ((l.byRight 4).add 1)).plus (l.add 1)).add 1
  have find := ((l.byRight 3).add 1).plus (high.mul slots)
  have work := ((f.first.byLeft 3).add 1).plus (planProduct (n := n) a le)
  have vol := w.mul (w.add 1)
  have file := ((h.mul l).mul (((work.plus vol).plus vol).add 3)).add 1
  have all := (l.mul (tableProduct a)).plus (find.plus file)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem restoreProduct (sp : u ≤ H+1) :
    (buildFactors H u n).Bound 6 1 0 150 (restoredCost H (leftLimit H u 0)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have l := leftProduct (n := n) sp
  have s := f.first.mul h
  have pad := s.plus (h.byLeft 2)
  have r := ((f.first.mul (h.add 1)).plus ((f.first.mul (s.add 1)).plus pad)).add 1
  have all := (l.mul (r.add 1)).add 1
  exact all.pad (by decide) (by decide) (by decide) (by decide)

end RangeLIS.Blocks

/-!
Rank refinement can replicate an object across the test coordinates.
We bound this multiplicity explicitly, and separately pay for each
representative of a pair of moments at every visited state.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def extraBits (H : Nat) (t : Tuning) :=
  (t.D+1)*t.rounds H

def searchFactors (H : Nat) (t : Tuning) :=
  buildFactors H t.u (width (extraBits H t))

variable {H n : Nat} {t : Tuning}

theorem growthCount (H : Nat) (t : Tuning) :
    ((t.features H).count+1)^t.rounds H ≤ width (extraBits H t) := by
  have a : width t.D+1 ≤ width (t.D+1) := by rw [width_next]; have := width_pos t.D; omega
  apply Nat.le_trans (Nat.pow_le_pow_left a _)
  exact Nat.le_of_eq (Nat.pow_mul 2 _ _).symm

theorem rateProduct (sched : Schedule) (hp : 0 < H) :
    (buildFactors H (tuning sched H).u n).Bound 3 16 0 5000
      (baseRate ((tuning sched H).features H) (sortHeight H) (panelCost H (tuning sched H).D)) := by
  let t := tuning sched H
  let f := buildFactors H t.u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have w := (widthOK (n := n) (wideOK sched hp)).sub (width_mono (smallD sched H))
  have he := (h.byRight rankDigits).add 1
  have j := (w.plus w).plus ((h.byLeft 4).add 1)
  have bank := ((((j.byLeft 2).add 8).mul he).plus (he.byLeft 8)).add 2
  have scale := f.first.sub (Nat.le_trans (Nat.succ_le_succ (tuned sched hp).span) (Nat.le_succ _))
  have read := (w.plus (((j.byLeft 2).add 1).mul scale)).add 1
  have packet := ((read.add 2).mul w).sub (Nat.sub_le _ (readCost (t.features H) (panelCost H t.D)+1))
  have square := (w.mul (((w.mul (packet.add 1)).add 1).add 1)).add 1
  have stats := (w.mul (read.add 1)).add 1
  have obj := stats.plus square
  have M := ((widthOK (n := n) (wideOK sched hp)).sub (width_mono (smallM sched H))).byRight 2
  have digits := M.sub (show width (t.m+1) ≤ width (t.m)*2 from Nat.le_refl _)
  have top := ((w.mul w).mul digits).add 1
  have kinds := top.mul top
  have size := f.first.sub (Nat.le_trans (Nat.succ_le_succ (tuned sched hp).height) (Nat.le_succ _))
  have pair := (packet.plus packet).plus size
  have inner := (kinds.mul (pair.add 1)).add 1
  have table := ((stats.plus (he.byLeft 8)).plus inner).add 7
  have all := (((bank.mul w).plus (obj.plus table)).plus (w.byLeft 2)).add 8
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem finalProduct (sched : Schedule) (hp : 0 < H) :
    let t := tuning sched H
    (searchFactors H t).Bound 11 22 1 1500000 (finalCost t H (leftLimit H t.u 0)) := by
  let t := tuning sched H
  let f := searchFactors H t
  let z := width (extraBits H t)
  have a := wideOK sched hp
  have s := objectSize (n := z) a
  have g := guideSize (n := z) a
  have growth := f.third.sub (Nat.le_trans (growthCount H t) (Nat.le_succ _))
  have rate := rateProduct (n := z) sched hp
  have w := (widthOK (n := z) a).sub (width_mono (smallD sched H))
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have e := (w.byRight 1).add 1
  have twin := h.plus (e.plus e)
  have finish := (((g.mul ((twin.add 2).add 2)).add 1).plus ((g.byRight 2).add 1)).plus (g.add 1)
  have all := finish.plus (s.mul (rate.mul growth))
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem perWidth (sched : Schedule) (hp : 0 < H) :
    (searchFactors H (tuning sched H)).Bound 11 22 1 10000000 (byWidth H (tuning sched H)) := by
  let t := tuning sched H
  let f := searchFactors H t
  let z := width (extraBits H t)
  have a := wideOK sched hp
  have s := slotsProduct (n := z) a (smallD sched H)
  have r := restoreProduct (n := z) a.span
  have c := supplyBound (n := z) a (smallD sched H)
  have x := extractProduct (n := z) a (smallD sched H)
  have data := (s.plus r).plus ((c.plus x).plus (finalProduct sched hp))
  have w := windowProduct (n := z) a.span
  have trays := (w.plus w).plus data
  have u := f.first.sub (Nat.succ_le_succ a.span)
  have j := histProduct H t.u z
  have all := (((j.plus j).plus ((u.plus trays).add 1)).byLeft 2).add 1
  exact all.pad (by decide) (by decide) (by decide) (by decide)

end RangeLIS.Blocks
