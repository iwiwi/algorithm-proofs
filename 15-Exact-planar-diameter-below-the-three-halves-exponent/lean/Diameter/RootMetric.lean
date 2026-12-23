module

public import Diameter.TreeEvents
public import Diameter.MSSP

@[expose] public section

/-!
# Tree witnesses and integer scaling

Multiply all primary lengths by the vertex count and add one
per arc. Every root path in the resulting tree has strictly
fewer arcs than the multiplier. Decoding the quotient gives
the original distance, and every selected parent stays tight.
-/

namespace Diameter

open Planar.QCircuit Multiple

variable {V D : Type} {A : Layout V D} {w : D → Int} {t : A.Tree}
  {q : V → Int} {x y : V} {n : Nat}

structure RootMetric (t : A.Tree) (w : D → Int) (q : V → Int) : Prop where
  zero : q t.root = 0
  step : ∀ x, x ≠ t.root → q x = q (t.parent x) + w (t.pick x)
  upper : ∀ d, q (A.vertex d) ≤ q (A.End d) + w d

namespace RootMetric

theorem path (r : RootMetric t w q) (x : V) : Walk (network A w) t.root x (q x) := by
  by_cases e : x = t.root
  · rw [e,r.zero]; exact .nil _
  rw [r.step _ e]
  exact (path r (t.parent x)).append (.one ⟨_,rfl,t.origin x,rfl⟩)
termination_by t.depth x
decreasing_by exact t.less e

theorem bound (r : RootMetric t w q) {c : Int} (p : Walk (network A w) x y c) :
    q y ≤ q x + c := by
  induction p with
  | nil => simp
  | step edge _ ih =>
    obtain ⟨e,rfl,rfl,rfl⟩ := edge
    have := r.upper e
    omega

theorem shortest (r : RootMetric t w q) (x : V) : Shortest (network A w) t.root x (q x) :=
  ⟨r.path x,fun _ p => by simpa [r.zero] using r.bound p⟩

theorem agree (r : RootMetric t w q) {δ : V → V → Int} (d : Realizes (network A w) δ)
    (x : V) : q x = δ t.root x :=
  Int.le_antisymm ((r.shortest x).2 _ (d _ _).1) ((d _ _).2 _ (r.path x))

def scale (n : Nat) (w : D → Int) (d : D) := w d * n + 1

def decode (n : Nat) (q : V → Int) (x : V) := q x / n

theorem scaled_pos (w : D → Int) (ok : ∀ d, 0 ≤ w d) (n : Nat) (d : D) :
    0 < scale n w d := by
  have := Int.mul_nonneg (ok d) (Int.natCast_nonneg n)
  unfold scale
  omega

theorem exact (I : Index V n) (r : RootMetric t (scale n w) q) (x : V) :
    q x = decode n q x * n + t.depth x := by
  by_cases e : x = t.root
  · simp [e,r.zero,decode,t.zero]
  have prev := exact I r (t.parent x)
  have step := r.step x e
  have d : t.depth x = t.depth (t.parent x)+1 := t.rise _ e
  have eq : q x = (decode n q (t.parent x)+w (t.pick x))*n + t.depth x := by
    rw [Int.add_mul]
    unfold scale at step
    omega
  have lt := Trees.depth_bound t I x
  have val : decode n q x = decode n q (t.parent x)+w (t.pick x) := by
    unfold decode
    rw [eq,Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]
    rfl
  rw [val]; exact eq
termination_by t.depth x
decreasing_by exact t.less e

theorem unscale (I : Index V n) (ok : ∀ d, 0 ≤ w d) (r : RootMetric t (scale n w) q) :
    RootMetric t w (decode n q) := by
  have pos : 0 < (n : Int) := by have := Trees.depth_bound t I t.root; omega
  constructor
  · simp [decode,r.zero]
  · intro x ne
    have depth : t.depth x = t.depth (t.parent x)+1 := t.rise _ ne
    have step := r.step _ ne
    unfold scale at step
    rw [exact I r x,exact I r (t.parent x)] at step
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos)
    rw [Int.add_mul]
    omega
  intro d
  have u := r.upper d
  unfold scale at u
  rw [exact I r (A.vertex d),exact I r (A.End d)] at u
  have depth := Trees.depth_bound t I (A.End d)
  by_cases isRoot : A.vertex d = t.root
  · have start := r.zero
    have nonneg := (r.path (A.End d)).nonnegative (by
      rintro _ _ _ ⟨e,_,_,rfl⟩
      exact Int.le_of_lt (scaled_pos w ok _ _))
    have qz := Int.ediv_nonneg nonneg (Int.le_of_lt pos)
    unfold decode
    rw [isRoot,start,Int.zero_ediv]
    exact Int.add_nonneg qz (ok _)
  have plus := t.positive isRoot
  apply Int.le_of_not_gt
  intro lt
  have h := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt lt) (Int.le_of_lt pos)
  rw [Int.add_mul,Int.one_mul,Int.add_mul] at h
  omega

end RootMetric
end Diameter
