module

public import RangeLIS.Service
public import RangeLIS.FastIndex

@[expose] public section

/-!
Total preparation and query work for the accelerated index, including all word costs.
-/

/-! Elementary arithmetic for tracking three independent factors in
the costs. Each charge carries the exponents and a numeric coefficient. -/

namespace RangeLIS.Fast

structure Factors where
  x : Nat
  y : Nat
  z : Nat
  px : 0 < x
  py : 0 < y
  pz : 0 < z

namespace Factors

def Bound (f : Factors) (a b c d v : Nat) :=
  v ≤ d*(f.x^a * f.y^b * f.z^c)

variable {f : Factors} {a b c d i j k m s t : Nat}

theorem Bound.pad (h : f.Bound a b c d s) (x : a ≤ i) (y : b ≤ j) (z : c ≤ k) (q : d ≤ m) :
    f.Bound i j k m s :=
  Nat.le_trans h (Nat.mul_le_mul q (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right f.px x) (Nat.pow_le_pow_right f.py y))
    (Nat.pow_le_pow_right f.pz z)))

theorem Bound.sub (h : f.Bound a b c d s) (le : t ≤ s) : f.Bound a b c d t :=
  Nat.le_trans le h

theorem Bound.mul (h : f.Bound a b c d s) (p : f.Bound i j k m t) :
    f.Bound (a+i) (b+j) (c+k) (d*m) (s*t) := by
  apply Nat.le_trans (Nat.mul_le_mul h p)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem Bound.plus (h : f.Bound a b c d s) (p : f.Bound i j k m t) :
    f.Bound (max a i) (max b j) (max c k) (d+m) (s+t) := by
  rw [Bound,Nat.add_mul]
  exact Nat.add_le_add (h.pad (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..)
    (Nat.le_refl _)) (p.pad (Nat.le_max_right ..) (Nat.le_max_right ..) (Nat.le_max_right ..)
    (Nat.le_refl _))

theorem fixed (f : Factors) (v : Nat) : f.Bound 0 0 0 v v := by simp [Bound]
theorem first (f : Factors) : f.Bound 1 0 0 1 f.x := by simp [Bound]
theorem second (f : Factors) : f.Bound 0 1 0 1 f.y := by simp [Bound]
theorem third (f : Factors) : f.Bound 0 0 1 1 f.z := by simp [Bound]

theorem Bound.add (h : f.Bound a b c d s) (t : Nat) : f.Bound a b c (d+t) (s+t) := by
  have z := h.plus (f.fixed t)
  simpa only [Nat.max_zero] using z

theorem Bound.byLeft (h : f.Bound a b c d s) (v : Nat) : f.Bound a b c (v*d) (v*s) := by
  simpa only [Nat.zero_add] using (f.fixed v).mul h

theorem Bound.byRight (h : f.Bound a b c d s) (v : Nat) : f.Bound a b c (d*v) (s*v) :=
  h.mul (f.fixed v)

theorem Bound.square (h : f.Bound a b c d s) : f.Bound (a+a) (b+b) (c+c) (d*d) (s^2) := by
  rw [Nat.pow_two]; exact h.mul h

end Factors

def buildFactors (H u n : Nat) : Factors :=
  ⟨H+2,width u,n+1,by omega,width_pos _,Nat.succ_pos _⟩

def askFactors (s : Schedule) (H : Nat) : Factors :=
  ⟨H+2,wideLimit s H+2,width (wideLimit s H),by omega,by omega,width_pos _⟩

end RangeLIS.Fast

namespace RangeLIS.Fast

/-! For X = H+2 and Y = 2^u, the primary lists use at most
13 X^3 Y slots per unit of padded length. The rank tables are built
for at most 68 X^6 Y^4 words per unit, including descendants. -/

structure ShapeOK (H u k : Nat) : Prop where
  span : u ≤ H+1
  group : k ≤ H+1
  under : k ≤ 2*u

variable {H u k n : Nat}

theorem wideOK (sched : Schedule) (hp : 0 < H) :
    ShapeOK H (knob (.wide sched) H).span (knob (.wide sched) H).inner := by
  refine ⟨spanOK sched hp,(knob_valid (.wide sched) hp).bound,?_⟩
  simp only [knob,fanWidth]
  omega

theorem widthOK (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 0 2 0 1 (width k) := by
  have m := width_mono a.under
  rw [Nat.mul_comm 2,width,width,Nat.pow_mul] at m
  exact ((buildFactors H u n).second.square).sub m

theorem histProduct (H u n : Nat) :
    (buildFactors H u n).Bound 2 0 0 5 (histCost H 0) := by
  let f := buildFactors H u n
  have x := f.first
  have h := x.sub (show H+1 ≤ H+2 by omega)
  have search := x.mul h
  exact ((((search.plus h).plus search).plus h).add 1).byLeft 1

theorem windowProduct (sp : u ≤ H+1) :
    (buildFactors H u n).Bound 3 1 0 10 (windowSteps H u 0) := by
  let f := buildFactors H u n
  have x := f.first
  have h := x.sub (show H+1 ≤ H+2 by omega)
  have y := f.second
  have take := (x.sub (Nat.succ_le_succ sp)).mul x
  have batch := (y.mul (take.add 1)).add 1
  have all := ((h.byLeft 1).mul ((batch.plus y).add 2)).add 1
  exact ((x.byLeft 3).byLeft 1).plus all

theorem leftProduct (sp : u ≤ H+1) :
    (buildFactors H u n).Bound 3 1 0 13 (leftLimit H u 0) := by
  let f := buildFactors H u n
  have x := f.first
  have h := x.sub (show H+1 ≤ H+2 by omega)
  have g := (h.byLeft 1).mul f.second
  have take := (x.sub (Nat.succ_le_succ sp)).mul x
  exact g.plus (((g.mul take).plus (histProduct ..)).byRight 2)

theorem stampProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 4 3 0 13 (stampLimit H u k 0) := by
  have h := (buildFactors H u n).first.sub (show H ≤ H+2 by omega)
  exact (h.mul (leftProduct a.span)).mul (widthOK a)

theorem rightProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 6 4 0 68 (rightLimit H u k 0) := by
  let f := buildFactors H u n
  have x := f.first
  have h := x.sub (show H ≤ H+2 by omega)
  have t := h.plus (x.mul (x.sub (show H+1 ≤ H+2 by omega)))
  have g := stampProduct (n := n) a
  have l := leftProduct (n := n) a.span
  exact ((g.plus l).add 1).plus ((((g.mul t).plus l).add 2).mul f.second)

theorem tableProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 4 2 0 4352 (tableSteps H k + 1) := by
  have y := widthOK (n := n) a
  have x := (buildFactors H u n).first
  have s := x.mul x
  have w : (buildFactors H u n).Bound 0 2 0 2 (width (k+1)) := by
    rw [width_next]; exact y.plus y
  exact ((w.mul (s.mul (s.byLeft 64))).byLeft 34).sub (table_bound ..)

theorem reelProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 2 5 0 60 (reelCost H u k) := by
  let f := buildFactors H u n
  have x := f.first
  have y := f.second
  have w := widthOK (n := n) a
  have br := (w.byLeft 2).sub (show branches k ≤ 2*width k from Nat.sub_le ..)
  have h := x.sub (show H+1 ≤ H+2 by omega)
  have k' := x.sub (Nat.succ_le_succ a.group)
  have line := (y.mul (k'.add 1)).add 1
  have plant := h.mul (line.add 1)
  have seed := k'.plus (((br.byLeft 2).mul (plant.add 1)).add 1)
  have rate := (seed.plus (((br.byLeft 2).plus w).add 2)).add 1
  exact br.mul rate

end RangeLIS.Fast

namespace RangeLIS.Fast

variable {H u k n : Nat}

theorem sortProduct {v a b d : Nat} (p : (buildFactors H u n).Bound a b 0 d v) :
    (buildFactors H u n).Bound (a+2) b 0 (d*24*33+1)
      (sortSteps (orderTime H) v (sortHeight H)) := by
  have x := (buildFactors H u n).first
  have j := (x.sub (show H+1 ≤ H+2 by omega)).byLeft 8
  have t := (x.sub (show H ≤ H+2 by omega)).byRight rankDigits
  exact ((p.mul ((j.byLeft 2).add 8)).mul (t.add 1)).add 1

theorem guideProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 7 6 0 70000 (guideTime H u k (leftLimit H u 0) (sortHeight H)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have high := f.first.sub (show H+1 ≤ H+2 by omega)
  have l := leftProduct (n := n) a.span
  have w := widthOK (n := n) a
  have slots := (((sortProduct l).plus ((l.byRight 4).add 1)).plus (l.add 1)).add 1
  have find := ((l.byRight 3).add 1).plus (high.mul slots)
  have file := ((h.mul l).mul (((reelProduct a).plus w).add 2)).add 1
  have all := (l.mul (tableProduct a)).plus (((f.fixed 0).plus find).plus file)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem rankProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 8 4 0 164000
      (rankSteps (rightLimit H u k 0) (orderTime H) rankDigits (sortHeight H)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have j := (f.first.sub (show H+1 ≤ H+2 by omega)).byLeft 8
  have t := h.byRight rankDigits
  have s := rightProduct (n := n) a
  have tree := (f.fixed (rankDigits+1)).plus (s.mul ((t.add 1).byLeft (rankDigits+8)))
  have find := (s.mul (((j.add 1).mul (t.add 1)).add 1)).add 1
  have all := (((sortProduct s).plus tree).plus find).add 1
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem rightTimeProduct (a : ShapeOK H u k) :
    (buildFactors H u n).Bound 9 6 0 720000 (rightTime H u (rightLimit H u k 0) (stampLimit H u k 0)) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have t := f.first.sub (Nat.succ_le_succ a.span)
  have s := rightProduct (n := n) a
  have y := f.second.sub (show arity H u ≤ width u from width_mono (Nat.min_le_right ..))
  have w := y.add 1
  have cost := rankProduct (n := n) a
  have grid := (w.mul (((w.mul (cost.add 1)).add 1).add 1)).add 1
  have items := (y.mul (t.add 1)).add 1
  have grow := (s.mul ((items.plus y).add 2)).add 1
  have level := ((grid.plus (sortProduct s)).plus grow).add 1
  have all := (h.plus ((stampProduct a).add 1)).plus (h.mul level)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem perUnit {g : Gear} (a : ShapeOK H g.span g.inner) :
    (buildFactors H g.span n).Bound 9 6 0 2000000 (unitCost H g) := by
  have h := histProduct H g.span n
  have w := windowProduct (n := n) a.span
  have cat := ((w.plus (guideProduct a)).plus w).plus (rightTimeProduct a)
  have x := (buildFactors H g.span n).first.sub (Nat.succ_le_succ a.span)
  have cost := (h.plus h).plus ((x.plus cat).add 1)
  exact ((cost.byLeft 2).add 1).pad (by decide) (by decide) (by decide) (by decide)

theorem bootProduct (H u n : Nat) :
    (buildFactors H u n).Bound 1 0 1 15 (bootSteps H n) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have buff := ((f.third.sub (Nat.le_succ n)).mul f.first).add 1
  have tune := h.byLeft 10
  have all := (h.plus ((h.plus buff).plus tune)).add 1
  exact all

theorem setupProduct {g : Gear} (e : H = logN n) (a : ShapeOK H g.span g.inner) :
    (buildFactors H g.span n).Bound 10 6 1 5000000 (setupSteps H g n+1) := by
  let f := buildFactors H g.span n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have y := (f.third.byLeft 2).sub (show width H ≤ 2*(n+1) by rw [e]; exact log_small _)
  have all := ((bootProduct H g.span n).plus (h.mul (y.mul (perUnit (g := g) a)))).add 1
  exact all.pad (by decide) (by decide) (by decide) (by decide)

end RangeLIS.Fast

namespace RangeLIS

/-- Work factor of the accelerated static lookup including
dictionary accesses and undo. The star schedule gives an
iterated logarithm times the height. -/
def swiftFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  Schedule.casesOn (motive := fun _ => Nat) s
    ((H+2)*(logN (logN H)+2)^4*(logN H+2))
    ((H+2)*(logStar H+1))
    (fun _ => (H+2)*(logN (logN H)+2)^4*(logN H+2))

/-- Work factor of the accelerated construction, including
the reserved space of all dictionary rows. -/
def swiftSetupFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let u := (H/m+m/2+1)/2+1
  (H+2)^11*2^(7*u)

namespace Fast

variable {H u k n : Nat} {sched : Schedule}

theorem tourProduct (a : levelCount H u ≤ 2*(wideLimit sched H+2)) :
    (askFactors sched H).Bound 1 2 0 1400 (turnToll H u) := by
  let f := askFactors sched H
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have cnt := (f.second.byLeft 2).sub a
  have fringe := (cnt.add 1).sub (show fringeSteps H u ≤ levelCount H u+1 by
    unfold fringeSteps; split <;> omega)
  have cmp := ((cnt.byLeft 6).add 1).byLeft (rankDigits+2)
  have aim := (cnt.add 1).mul (cmp.add 1)
  have move := (fringe.plus aim).add 1
  have all := ((f.first.mul move).plus (h.byLeft 6)).add 2
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem queryProduct {g : Gear} (hp : 0 < H) (e : g = knob (.wide sched) H) :
    (askFactors sched H).Bound 1 3 1 6000 (querySteps H g+1) := by
  let f := askFactors sched H
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have a : levelCount H g.span ≤ 2*(wideLimit sched H+2) := by rw [e]; exact wide_groups sched H
  have cnt := (f.second.byLeft 2).sub a
  have b := knob_levels (.wide sched) hp
  rw [←e] at b
  have w : width (level g.inner H+1)-1 ≤ 2*width (wideLimit sched H) := by
    have := width_mono (show level g.inner H+1 ≤ wideLimit sched H from b)
    omega
  have rate := ((tourProduct a).mul ((f.third.byLeft 2).sub w)).add 1
  have examine := rate.plus (h.byLeft 4)
  have groups := cnt.mul (examine.add 1)
  have stack := (h.plus (cnt.mul ((h.byLeft 2).add 1))).plus ((h.byLeft 2).add 0)
  have all := (((stack.plus groups).plus h).add 1)
  exact all.pad (by decide) (by decide) (by decide) (by decide)

theorem cheapQuery {g : Gear} (hp : 0 < H) (e : g = knob (.wide sched) H) (n : Nat) :
    (buildFactors H g.span n).Bound 10 6 1 5000000 (querySteps H g+1) := by
  let f := buildFactors H g.span n
  have l := log_below H
  have j := log_shrink (log_two hp)
  have := wideUpper sched H
  have a := Nat.le_trans (width_mono this) (log_small (logN H))
  have len := (f.first.byLeft 2).sub (show width (wideLimit sched H) ≤ 2*(H+2) by omega)
  have span := (f.first.byLeft 2).sub (show wideLimit sched H+2 ≤ 2*(H+2) by omega)
  have r := queryProduct hp e
  simp only [Factors.Bound,askFactors,Nat.pow_one,Nat.pow_succ _ 2,Nat.pow_two] at r
  have a := (((f.first.mul ((span.mul span).mul span)).mul len).byLeft 6000).sub r
  exact a.pad (by decide) (by decide) (by decide) (by decide)

theorem star_cost (H : Nat) :
    (wideLimit .star H+2)^4 * width (wideLimit .star H) ≤ 32768*(logStar H+1) := by
  let m := wideLimit .star H
  by_cases lo : m ≤ 4
  · have a := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right lo 2) 4) (width_mono lo)
    exact Nat.le_trans a (Nat.le_trans (by decide : (4+2)^4*width 4 ≤ 32768)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have le : 5*m ≤ logN (logStar H) := by simp only [m,wideLimit] at lo ⊢; omega
  have h : m+2 ≤ width (m+1) := by
    have a : m < width m := Nat.lt_two_pow_self
    rw [width_next]; omega
  have c := Nat.mul_le_mul_right (width m) (Nat.pow_le_pow_left h 4)
  have b := Nat.le_trans (width_mono le) (log_small (logStar H))
  rw [width,width,←Nat.pow_mul,←Nat.pow_add,show (m+1)*4+m = 4+5*m by omega,Nat.pow_add] at c
  change _ ≤ 16*width (5*m) at c
  exact Nat.le_trans c (by omega)

theorem queryFactor (sched : Schedule) (n : Nat) :
    (logN n+2)*(wideLimit sched (logN n)+2)^4 * width (wideLimit sched (logN n)) ≤
      32768*swiftFactor sched n := by
  let H := logN n
  have common : (H+2)*(logN (logN H)+2)^4 * width (logN (logN H)) ≤
      32768*((H+2)*(logN (logN H)+2)^4*(logN H+2)) := by
    have a := log_small (logN H)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (show width (wideLimit .regular H) ≤ 32768*(logN H+2) by
      simp only [wideLimit]; omega))
    exact Nat.le_of_eq (by ac_rfl)
  cases sched with
  | regular => exact common
  | limited r =>
    have le := wideUpper (.limited r) H
    exact Nat.le_trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) 4))
      (width_mono le)) common
  | star =>
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (star_cost H))
    exact Nat.le_of_eq (by simp only [swiftFactor,H]; ac_rfl)

def coefficient (v : Nat) := 1000000+200000000*v

variable {v j : Nat} {g : Gear}

theorem queryBill (e : g = knob (.wide sched) (logN n)) (steps : j ≤ (querySteps (logN n) g+1)*v) :
    askUnits (.wide sched) n j ≤ coefficient v*swiftFactor sched n := by
  let H := logN n
  let f := askFactors sched H
  have a := ((queryProduct (log_positive n) e).byRight v).sub steps
  have all := ((f.fixed 20).plus a).mul f.second
  have bound : askUnits (.wide sched) n j ≤ (20+6000*v)*
      ((H+2)*(wideLimit sched H+2)^4*width (wideLimit sched H)) := by
    simpa only [askUnits,latency,Factors.Bound,f,H,askFactors,Nat.zero_max,Nat.add_zero,
      Nat.pow_one,Nat.mul_one] using all
  apply Nat.le_trans bound
  apply Nat.le_trans (Nat.mul_le_mul_left _ (queryFactor sched n))
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold coefficient; omega)

theorem constructionBill (e : g = knob (.wide sched) (logN n))
    (bound : (buildFactors (logN n) g.span n).Bound 10 6 1 5000000 j) (v : Nat) :
    charge n (j*v) * RangeLIS.fanout (.wide sched) n ≤ coefficient v*(n+1)*swiftSetupFactor sched n := by
  let H := logN n
  let f := buildFactors H g.span n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have radix : radixBits (.wide sched) H ≤ g.span := by
    rw [e]
    simp only [H,knob,initialSize,target,radixBits,fanWidth]
    omega
  have digits := f.second.sub (show RangeLIS.fanout (.wide sched) n ≤ width g.span from width_mono radix)
  have total := ((((f.third.byLeft 20).plus (bound.byRight v)).mul h).mul digits)
  have b : charge n (j*v) * RangeLIS.fanout (.wide sched) n ≤
      coefficient v*((H+2)^11*width g.span^7*(n+1)) := by
    simpa only [Factors.Bound,f,H,buildFactors,Nat.zero_max,Nat.add_zero,Nat.max_self,
      Nat.pow_one,Nat.mul_one,charge] using (total.pad (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (show ((20+5000000*v)*1)*1 ≤ coefficient v by unfold coefficient; omega))
  apply Nat.le_trans b
  rw [Nat.mul_comm (coefficient v) (n+1),Nat.mul_assoc, Nat.mul_comm (n+1)]
  rw [e]
  unfold swiftSetupFactor width
  simp only [H,knob,fanWidth,initialSize,target,←Nat.pow_mul]
  rw [Nat.mul_comm 7]
  exact Nat.le_of_eq (by ac_rfl)

theorem fullBill {t : Nat} (e : g = knob (.wide sched) (logN n)) (steps : t ≤ j*v)
    (bound : (buildFactors (logN n) g.span n).Bound 10 6 1 5000000 j) :
    charge n t * RangeLIS.fanout (.wide sched) n ≤ coefficient v*(n+1)*swiftSetupFactor sched n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left steps _)))
    (constructionBill e bound v)

end Fast
end RangeLIS

namespace RangeLIS.Fast

/-! Both residual factors have a uniform power estimate, the
first in n and the second in the logarithmic height H. -/

variable {C M i j t n : Nat} {sched : Schedule}

theorem insideWide (sched : Schedule) (n : Nat) : swiftSetupFactor sched n ≤ 2^10 * setupFactor (.wide sched) n ^ 2 := by
  let H := logN n
  let J := wideLimit sched H
  let g := H/J+J/2
  let u := (g+1)/2+1
  have exp : 7*u ≤ 10+2*g*2 := by unfold u; omega
  have a := Nat.pow_le_pow_right (show 0 < H+2 by omega) (by decide : 11 ≤ 8*2)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) exp
  apply Nat.le_trans (Nat.mul_le_mul a b)
  change (H+2)^(8*2) * 2^(10+2*g*2) ≤ 2^10*((H+2)^8*2^(2*g))^2
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_add 2]
  exact Nat.le_of_eq (by ac_rfl)

theorem steady (sched : Schedule) (n : Nat) :
    swiftFactor sched n ≤ (logN n+2)*setupFactor .batch (logN n) := by
  let H := logN n
  cases sched with
  | regular | limited _ =>
    have le := log_shrink (log_two (log_positive n))
    have a := Nat.pow_le_pow_left (Nat.add_le_add_right le 2) 4
    change (H+2)*_*(logN H+2) ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul_right _ a)
    rw [←Nat.pow_succ]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 4+1 ≤ 8))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  | star =>
    have small : logStar H+1 ≤ logN H+2 := by
      by_cases lo : H < 4
      · rw [star_low lo]; omega
      rw [star_high (by omega)]
      have := star_small (logN H)
      omega
    apply Nat.mul_le_mul_left
    apply Nat.le_trans small
    exact Nat.le_trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

def swiftPenalty (d : Nat) := (2^10)^d * penalty (2*d) + penalty d

theorem buildGrowth (a : i ≤ C*(n+1)*swiftSetupFactor sched n) (d : Nat) (ok : sched.grows) :
    i^d ≤ C^d * swiftPenalty d * (n+1)^(d+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans a (Nat.mul_le_mul_left _ (insideWide sched n))) d)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul (setupFactor (.wide sched) n)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (overhead_subpower (.wide sched) n (2*d) (ok.fits _))))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (C^d)
    (show (2^10)^d * penalty (2*d) ≤ swiftPenalty d from Nat.le_add_right ..)))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (n+1) d]; ac_rfl)

theorem askGrowth (a : i ≤ C*swiftFactor sched n) (d : Nat) :
    i^d ≤ C^d * swiftPenalty d * (logN n+2)^(d+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans a (Nat.mul_le_mul_left _ (steady sched n))) d)
  rw [Nat.mul_pow,Nat.mul_pow]
  have c := Nat.le_trans (overhead_subpower .batch (logN n) d (fun _ h => by cases h))
    (Nat.mul_le_mul (show penalty d ≤ swiftPenalty d from Nat.le_add_left ..) (by omega : logN n+1 ≤ logN n+2))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (logN n+2) d]; ac_rfl)

theorem buildPoly (sched : Schedule) (n : Nat) : swiftSetupFactor sched n ≤ 2^138*(n+1)^2 := by
  apply Nat.le_trans (insideWide sched n)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (CPU.uniform_factor (.wide sched) n) 2))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.le_refl _

theorem pricing (a : charge n i * RangeLIS.fanout (.wide sched) n ≤ C*(n+1)*swiftSetupFactor sched n) :
    (20*(n+1)+i)*RangeLIS.fanout (.wide sched) n ≤ (C*2^138)*(n+1)^3 := by
  have h : 20*(n+1)+i ≤ charge n i := Nat.le_mul_of_pos_right _ (log_positive n)
  apply Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ h) a)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (buildPoly sched n))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (n+1) 2]; ac_rfl)

theorem combine (pre : charge n i * RangeLIS.fanout (.wide sched) n ≤ C*(n+1)*swiftSetupFactor sched n)
    (ask : charge n j * RangeLIS.fanout (.wide sched) n ≤ M*(n+1)*swiftSetupFactor sched n) :
    charge n (i+j) * RangeLIS.fanout (.wide sched) n ≤ (C+M)*(n+1)*swiftSetupFactor sched n := by
  rw [Nat.add_mul C,Nat.add_mul (C*(n+1))]
  apply Nat.le_trans _ (Nat.add_le_add pre ask)
  unfold charge
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end RangeLIS.Fast

namespace RangeLIS.CPU

/-! The same word convention has room for the accelerated setup.
For addressability it is enough to prove a cubic upper bound with
a moderate constant, independently of the asymptotic estimates. -/

def swiftOffset (L : List Code) (M C : Nat) := logN (scaleOf L M (C*2^138))

theorem four_power {m : Nat} (a : 5 ≤ m) : 4*m+1 ≤ 2^m := by
  induction a with
  | refl => decide
  | @step m lower ih =>
    have : 1 ≤ m := Nat.le_trans (by decide) lower
    rw [Nat.pow_succ]; omega

theorem cubic_fit (S n : Nat) :
    (bits (logN S) n+1)*(S*(n+1)^3) < 2^bits (logN S) n := by
  let w := bits (logN S) n
  let m := logN S + logN n + 4
  let t := logN S + 3*logN n + 4
  have pos := log_positive S
  have l : w+1 ≤ 2^m := Nat.le_trans (by unfold w bits m; omega)
    (four_power (by unfold m; omega))
  have r : S*(n+1)^3 < 2^t := by
    have a := Nat.lt_trans (Nat.lt_succ_self S) (log_fit S)
    have b := Nat.pow_le_pow_left (Nat.le_of_lt (log_fit n)) 3
    rw [←Nat.pow_mul,Nat.mul_comm (logN n) 3] at b
    have c := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n := 3) (by omega : 0 < n+1))
    apply Nat.lt_of_lt_of_le c
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  have eq : 2^w = 2^m*2^t := by rw [←Nat.pow_add]; congr 1; unfold w bits m t; omega
  change (w+1)*_ < 2^w
  rw [eq]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
    (Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide)))

variable {n t C B k j : Nat}

theorem cubic_base (pos : 0 < B) (poly : (20*(n+1)+t)*B ≤ C*(n+1)^3) (L : List Code) (M : Nat) :
    bookSize L+M+(limit n*limit n)+2*(limit n+(64*(n+1)+t)+1)+300000*((20*(n+1)+t)*B)
      ≤ scaleOf L M C*(n+1)^3 := by
  have bound : (20*(n+1)+t)*B ≤ C*(n+1)*(n+1)^2 := by
    rw [Nat.mul_assoc,←Nat.pow_succ']
    exact poly
  apply Nat.le_trans (base_ineq pos bound L M)
  rw [show (n+1)^3=(n+1)*(n+1)^2 from Nat.pow_succ',←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have v := Nat.le_mul_of_pos_right (bookSize L+M+2000000) (Nat.succ_pos n)
  rw [scaleOf,scaleOf,Nat.add_mul, Nat.mul_assoc 301000]
  exact Nat.add_le_add_right v _

theorem swiftSized {sched : Schedule} (a : charge n t * fanout (.wide sched) n ≤ C*(n+1)*swiftSetupFactor sched n)
    (L : List Code) (M : Nat) :
    let w := bits (swiftOffset L M C) n
    Allows (.wide sched) w n L t ∧ cost M n (fanout (.wide sched) n) (2*gas w (64*(n+1)+t)) < 2^w :=
  allocations (by unfold bits; omega) (plan_ok (.wide sched) (by unfold bits; omega))
    (large_ineq (cubic_base (fanout_pos ..) (Fast.pricing a) L M) (cubic_fit _ _))

end RangeLIS.CPU
