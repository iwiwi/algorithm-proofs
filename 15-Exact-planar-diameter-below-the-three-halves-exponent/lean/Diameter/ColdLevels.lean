module

public import Diameter.Weigh
public import Diameter.Bisection
public import Diameter.TreeEvents

@[expose] public section

/-!
# Locating the transition level for a short balanced cycle

The weight test uses a new component computation at each bisection
point. All incidence counts are obtained by keyed sums.
-/

namespace Diameter.Separator

open Planar.QCircuit Planar.Credit Cycles

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {level : V → Nat} {j : Nat}

structure Data (V D F : Type) (n h f : Nat) where
  A : Layout V D
  face : D → F
  vertices : Index V n
  darts : Index D h
  faces : Index F f

def data (S : A.Sphere face n h f) : Data V D F n h f :=
  ⟨A,face,S.vertices,S.darts,S.faces⟩

structure Fits (n h f k : Nat) : Prop where
  primal : n+h < 2^k
  dual : f+h < 2^k

def cold (g : Data V D F n h f) (level : V → Nat) (j : Nat) : Meter (F → Bool) :=
  let t := Buckets.build g.darts (fun d => code g.faces (g.face d))
    (fun d => if level (g.A.vertex d) < j then 1 else 0) f
  ⟨fun x => decide ((Meter.read t.out (code g.faces x)).out = 0),t.work+2⟩

theorem cold_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (lev : ∀ x, level x = a.depth x) (j : Nat) :
    let z := cold (data S) level j
    (∀ x, z.out x = true ↔ Layout.Cold a face j x) ∧ z.work ≤ Buckets.fee h f k+2 := by
  have small (d : D) : code S.faces (face d) < f := (S.faces.key _).isLt
  let w (d : D) := if level (A.vertex d) < j then 1 else 0
  obtain ⟨v,b⟩ := Buckets.build_spec S.darts small w (k:=k) (by have := cap.dual; omega)
  refine ⟨fun x => ?_,Nat.add_le_add_right b _⟩
  let group := fun d => code S.faces (face d) = code S.faces x
  change decide ((Meter.read (Buckets.build S.darts (fun d => code S.faces (face d))
    w f).out (code S.faces x)).out = 0) = true ↔ _
  rw [decide_eq_true_eq,v (code S.faces x) (S.faces.key x).isLt]
  change S.darts.mass w group = 0 ↔ _
  constructor
  · intro zero d dx
    have hit : group d := by simp [group,dx]
    have l := dominates (fun x => @ite Nat (group x) (Classical.propDecidable _) (w x) 0)
      (S.darts.all d)
    change (@ite Nat (group d) (Classical.propDecidable _) (w d) 0) ≤
      S.darts.mass w group at l
    rw [ite_eq_left hit,zero] at l
    simp [w,lev] at l
    exact l
  intro yes
  have eq : S.darts.mass w group = S.darts.mass (fun _ => 0) group := by
    unfold Index.mass
    apply total_congr
    intro d _
    by_cases t : group d
    · have h := yes d (S.faces.inj (Fin.ext t))
      simp [t,w,lev,h]
    simp [t]
  rw [eq,Index.mass]
  simp [total_const]

def clusters (g : Data V D F n h f) (level : V → Nat) (w : F → Nat) (k j : Nat) :=
  let u := cold g level j
  (Components.weigh (g.A.mirror g.face) g.faces g.darts u.out w k).add (u.work+1)

def clusterFee (h f k : Nat) := Buckets.fee h f k + 3 + Components.price f h k

theorem clusters_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (lev : ∀ x, level x = a.depth x) (w : F → Nat) (j : Nat) :
    let z := clusters (data S) level w k j
    Components.Weighed (A.mirror face) S.faces w (Layout.Cold a face j) z.out ∧
    z.work ≤ clusterFee h f k := by
  obtain ⟨a,t⟩ := cold_spec S cap lev j
  obtain ⟨ok,c⟩ := Components.weigh_spec S.toValid.mirror S.faces S.darts w a cap.dual
  exact ⟨ok,Nat.add_le_add (Nat.add_le_add_right t _) c⟩

def test (g : Data V D F n h f) (level : V → Nat) (w : F → Nat) (k j : Nat) :
    Meter Bool :=
  let u := clusters g level w k j
  let W := g.faces.weight w
  ⟨g.faces.list.any (fun x => decide (11*W < 12*u.out.mass x)),u.work+6*f+4⟩

def testFee (h f k : Nat) := clusterFee h f k + 6*f + 4

theorem test_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (lev : ∀ x, level x = a.depth x) (w : F → Nat) (j : Nat) :
    let z := test (data S) level w k j
    (z.out = true ↔ Layout.Giant a face S.faces w j) ∧ z.work ≤ testFee h f k := by
  obtain ⟨p,b⟩ := clusters_spec S cap lev w j
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right b _) _⟩
  simp only [test,List.any_eq_true,decide_eq_true_eq,p.mass,Layout.Giant,Layout.Ice]
  simp [data,S.faces.all]

def pivot (g : Data V D F n h f) (level : V → Nat) (w : F → Nat) (k : Nat) :
    Meter Nat :=
  let z := bisect (test g level w k) 0 n
  ⟨z.out-1,z.work+1⟩

def pivotFee (h f k : Nat) := 2+(testFee h f k+1)*k

theorem pivot_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (lev : ∀ x, level x = a.depth x) (w : F → Nat) (pos : 0 < S.faces.weight w) :
    let z := pivot (data S) level w k
    z.out < n ∧ (∀ j, j ≤ z.out → Layout.Giant a face S.faces w j) ∧
      (∀ j, z.out < j → ¬Layout.Giant a face S.faces w j) ∧
      z.work ≤ pivotFee h f k := by
  obtain ⟨l,left,right⟩ := Layout.giant_last S a w pos
  have lim : l < n := by
    obtain ⟨x,hx⟩ := left l (Nat.le_refl _)
    obtain ⟨d,dx⟩ := S.regions.full x
    have ok : Layout.Cold a face l x := by
      apply Classical.byContradiction
      intro miss
      rw [S.faces.zero w (fun _ h => miss h.1)] at hx
      omega
    exact Nat.lt_of_le_of_lt (ok d dx) (Trees.depth_bound a S.vertices _)
  obtain ⟨eq,c⟩ := bisect_spec (a:=0) (s:=n) (p:=test (data S) level w k)
    (r:=l+1) (fee:=testFee h f k) (l:=k) (by have := cap.primal; omega) (by omega)
    (by omega) (by
      intro j _ _
      have u := test_spec S cap lev w j
      exact ⟨u.1.trans ⟨fun q => Nat.lt_succ_of_le (Nat.le_of_not_gt (fun lt => right _ lt q)),
        fun b => left _ (Nat.le_of_lt_succ b)⟩,u.2⟩)
  simp only [pivot,eq,Nat.add_sub_cancel,pivotFee]
  exact ⟨lim,left,right,by omega⟩

end Diameter.Separator
