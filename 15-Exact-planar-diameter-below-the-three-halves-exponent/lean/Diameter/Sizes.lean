module

public import Diameter.FarDisk

@[expose] public section

/-!
# Widths and storage budgets

The singleton case has one normalized vector, independently of the edge
bound. There are no gap increments to store in that case.
-/

namespace Diameter

open Planar.QCircuit Names

def types (s W : Nat) := if s = 1 then 1 else profiles s W

theorem types_pos (s W : Nat) : 0 < types s W := by
  rw [types]
  split
  · decide
  exact Nat.pow_pos (Nat.succ_pos _)

theorem Names.singleton {X : Type} {f : X → Nat → Int} {n : Nat} (one : n ≤ 1) :
    Counts f n 1 := by
  rintro (_|⟨x,(_|⟨y,ys⟩)⟩) memo
  · simp
  · simp
  obtain ⟨i,lt,ne⟩ := (List.pairwise_cons.mp memo).1 y (List.mem_cons_self ..)
  have : i = 0 := by omega
  subst i
  simp [delta] at ne

structure Sizes where
  micro : Nat
  steps : Nat
  span : Nat
  barrier : Nat
  inner : Nat
  D : Nat
  H : Nat
  P : Nat
  W : Nat

namespace Sizes

variable (a : Sizes)

def T := a.micro*a.steps
def R := types a.T a.W
def L := types a.micro a.W
def C := if a.T = 1 then 0 else 6*a.span*a.T*a.W

def innerCap := if a.T = 1 then 0 else 6*a.micro*a.T*a.W

def extent := if a.T = 1 then 0 else 6*a.T*a.T*a.W

def scale : Cuts.Frame.Scale :=
  ⟨a.T,a.steps,a.L,a.C,a.barrier,a.span,a.micro,a.innerCap,a.inner,a.extent⟩

def Y := a.R + a.L + a.T + a.scale.bands + a.scale.options

structure Valid (a : Sizes) (k m N A : Nat) : Prop where
  micro : 0 < a.micro
  steps : 0 < a.steps
  span : a.micro ≤ a.span
  barrier : 0 < a.barrier
  inner : 0 < a.inner
  threshold : 0 < a.D
  count : N ≤ A*a.D
  rows : N < 2^k
  room : 5*Reward.span a.H < 2^k
  bands : a.scale.bands ≤ 2^k
  names : a.R*m ≤ 2^k
  probes : a.steps*(4*m) < 2^k

theorem Valid.width {a : Sizes} {k m N A : Nat} (h : a.Valid k m N A) :
    0 < a.T := Nat.mul_pos h.micro h.steps

end Sizes

namespace Opening.Panel

variable {X Y F V : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k N W s : Nat} {o : Origin G} {r : Gallery u face n}
  {p : u.p.F} {H : X → Nat} (l : Panel r o p k) {c : Cuts l.sites.b m}

theorem localSize (S : G.Sphere face n h f) (grade : Graded o W H) (faith : o.Exact)
    (big : Cuts.Aligned l.place s c) (pos : 0 < s) (y : V → r.V p) (i : Fin m) :
    Counts (row c (l.rows y) i) (c.len i) (types s W) := by
  rw [types]
  split
  next eq => subst s;exact Names.singleton (Cuts.width big pos _)
  exact l.localCount S grade big pos faith y i

theorem globalSize (S : G.Sphere face n h f) (grade : Graded o W H) (faith : o.Exact)
    (big : Cuts.Aligned l.place s c) (pos : 0 < s) {w : V → Fin l.sites.b → Int}
    (y : V → o.Point) (valid : ∀ x j, Shortest o.original (y x) (l.source j) (w x j))
    (i : Fin m) : Counts (row c w i) (c.len i) (types s W) := by
  rw [types]
  split
  next eq => subst s;exact Names.singleton (Cuts.width big pos _)
  exact l.globalCount S grade big pos faith y valid i

theorem localPrice (S : G.Sphere face n h f) (grade : Graded o W H) (faith : o.Exact)
    (big : Cuts.Aligned l.place s c) (pos : 0 < s) (I : Index V N) (cap : N < 2^k)
    {B : Book} {v : V → Rope} {y : V → r.V p} (st : Stored B k v (l.rows y)) :
    let t := l.localNames I c v
    Full c (l.rows y) (types s W) t.out ∧
    t.work ≤ totalFee N m s (cmpRate l.sites.b k) (5+k) (types s W) k :=
  combine_spec cap (Cuts.width big pos) (ropeValid st I)
    (l.localSize S grade faith big pos y)

theorem increments {a : Sizes} (S : G.Sphere face n h f) (grade : Graded o a.W H)
    (faith : o.Exact) (big : Cuts.Aligned l.place a.T c) (tl : 0 < a.T) (y : V → r.V p) (i : Fin m) (x : V) :
    Window.Smooth (row c (l.rows y) i) a.C (c.gaps i l.place a.span a.micro).out.short x := by
  unfold Sizes.C
  split
  next eq =>
    have e : (c.gaps i l.place a.span a.micro).out.short = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j m
      have := (Cuts.short_mem _).mp m
      have w : c.len i ≤ a.T := Cuts.width big tl i
      have := c.endIndex i
      omega
    simp [Window.Smooth,e,Planar.Credit.total]
  exact l.smooth c (s:=a.micro) (M:=a.span) S grade faith big tl y i x

theorem innerIncrements {a : Sizes} (S : G.Sphere face n h f) (grade : Graded o a.W H)
    (faith : o.Exact) (big : Cuts.Aligned l.place a.T c) (tl : 0 < a.T)
    (y : V → r.V p) (i : Fin m) (x : V) :
    Window.Smooth (row c (l.rows y) i) a.innerCap (c.gaps i l.place a.span a.micro).out.near x := by
  unfold Sizes.innerCap
  split
  next eq =>
    have e : (c.gaps i l.place a.span a.micro).out.near = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j m
      have := (Cuts.near_mem _).mp m
      have w : c.len i ≤ a.T := Cuts.width big tl i
      have := c.endIndex i
      omega
    simp [Window.Smooth,e,Planar.Credit.total]
  exact l.smooth c (s:=a.micro) (M:=a.micro) S grade faith big tl y i x

theorem limitsRise {a : Sizes} (S : G.Sphere face n h f) (grade : Graded o a.W H)
    (faith : o.Exact) (big : Cuts.Aligned l.place a.T c) (tl : 0 < a.T)
    (y : V → r.V p) (i : Fin m) (x : V) :
    (c.rise i (l.rows y) x).natAbs ≤ a.extent := by
  have lo := c.has_lo i
  have hi := c.col_mem i (c.lastIndex i)
  rw [c.endSite] at hi
  unfold Sizes.extent
  split
  next eq =>
    have u : c.len i ≤ a.T := Cuts.width big tl i
    have := c.endIndex i
    have e : c.hi i = c.lo i := by
      rw [←c.endSite,show c.lastIndex i = 0 by omega,c.col_first]
    simp [Cuts.rise,e]
  obtain ⟨⟨_,u₀,h₀⟩,⟨_,u₁,h₁⟩⟩ := (l.sameGap S grade faith (c.lo i) (c.hi i)
    (Nat.le_of_lt (Cuts.nearby big tl lo hi)) (Nat.le_of_lt (Cuts.nearby big tl hi lo))).1
  let z t := l.shortest (l.sites.ix.val t) (y x)
  have u := (z (c.lo i)).2 _ (u₀.append (z (c.hi i)).1)
  have v := (z (c.hi i)).2 _ (u₁.append (z (c.lo i)).1)
  unfold Cuts.rise rows dist
  omega

theorem prices {P H : Nat} (y : V → r.V p) (hi : ∀ d, o.w d ≤ (P : Int))
    (le : l.sectionAt.vertices.n*P ≤ H) : Small (l.rows y) H := by
  constructor
  · intro x j
    apply (l.shortest _ _).1.nonnegative
    rintro _ _ _ ⟨d,_,_,rfl⟩
    exact positive o.pos d.val
  intro x j
  apply Int.le_trans _ (Int.ofNat_le.mpr le)
  apply (l.shortest _ _).bounded l.sectionAt.vertices.ix
  rintro _ _ _ ⟨d,_,_,rfl⟩
  exact edge_bound hi d

end Opening.Panel
end Diameter
