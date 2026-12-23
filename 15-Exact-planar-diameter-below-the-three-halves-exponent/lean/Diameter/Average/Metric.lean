module

public import Diameter.Average.Factor

@[expose] public section

/-!
# Using exact endpoint distances in place of arc costs
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W k M s : Nat}
    {w : Y → Int} {H : Graph X} {δ : X → X → Int} {p : X → Int} {o : X}
    {q : Y → Nat}

variable {x y : X} {c : Int} {t : X → X → Int}

def onEdge (A : Layout X Y) (δ : X → X → Int) (p : X → Int) (i : Y) :=
  δ (A.End i) (A.vertex i)+p (A.vertex i)-p (A.End i)

def trips (A : Layout X Y) (δ : X → X → Int) (i : Y) :=
  (δ (A.End i) (A.vertex i) + δ (A.vertex i) (A.End i)).toNat

def Fits (A : Layout X Y) (δ : X → X → Int) (p : X → Int) (q : Y → Nat) (s : Nat) :=
  ∀ i, (s : Int) * (q i : Int) = onEdge A δ p i

theorem adjusted {a : Y → Nat} (l : ∀ i, (a i : Int) = onEdge A δ p i)
    (m : ∀ i, s ∣ a i) : Fits A δ p (shrinkBy a s) s := by
  intro i
  rw [←Int.natCast_mul,shrinkBy,Nat.mul_div_cancel' (m i),l]

theorem small_edge (r : Realizes H δ) (d : ∀ x, Shortest H x o (p x))
    (A : Layout X Y) (i : Y) :
    0 ≤ onEdge A δ p i ∧ onEdge A δ p i ≤ (trips A δ i : Int) := by
  have g := exact_price d
  have := g.walk (r (A.End i) (A.vertex i)).1
  have := g.walk (r (A.vertex i) (A.End i)).1
  unfold onEdge trips
  omega

theorem multiples {a : Y → Nat} (r : Realizes H δ) (d : ∀ x, Shortest H x o (p x))
    (lat : Lattice H s) (l : ∀ i, (a i : Int) = onEdge A δ p i) (i) : s ∣ a i := by
  have h := lat _ _ _ _ _ _ (r (A.End i) (A.vertex i)) (d _) (d _)
  change (s : Int) ∣ onEdge A δ p i at h
  rw [←l] at h
  exact Int.ofNat_dvd.mp h

def reduced (A : Layout X Y) (q : Y → Nat) := network A (fun d => (q d : Int))

variable (r : Realizes H δ) (fit : Fits A δ p q s)
    (sub : ∀ x y c, H x y c → network A w x y c)

include r fit

theorem down (a : Walk (reduced A q) x y c) :
    ∃ z, Walk H x y z ∧ z+p y-p x = (s : Int)*c := by
  induction a with
  | nil => exact ⟨_,.nil _,by simp⟩
  | step e _ ih =>
    obtain ⟨i,rfl,rfl,rfl⟩ := e
    obtain ⟨_,a,e⟩ := ih
    refine ⟨_,(r _ _).1.append a,?_⟩
    rw [Int.mul_add,fit,onEdge]
    omega

include sub

theorem up (a : Walk H x y c) :
    ∃ k, Walk (reduced A q) x y k ∧ (s : Int)*k ≤ c+p y-p x := by
  induction a with
  | nil x => exact ⟨_,.nil _,by simp⟩
  | @step x v y b w e _ ih =>
    obtain ⟨_,m,l⟩ := ih
    have h := (r x v).2 _ (.one e)
    obtain ⟨i,rfl,rfl,rfl⟩ := sub _ _ _ e
    refine ⟨_,.step ⟨i,rfl,rfl,rfl⟩ m,?_⟩
    rw [Int.mul_add,fit,onEdge]
    omega

theorem exact (a : Realizes (reduced A q) t) (x y : X) :
    (s : Int)*t x y = δ x y+p y-p x := by
  obtain ⟨_,pth,hi⟩ := up r fit sub (r x y).1
  have lo := Int.le_trans (Int.mul_le_mul_of_nonneg_left ((a x y).2 _ pth)
    (Int.natCast_nonneg _)) hi
  obtain ⟨_,u,h⟩ := down r fit (a x y).1
  have := (r x y).2 _ u
  omega

end Diameter.Average
