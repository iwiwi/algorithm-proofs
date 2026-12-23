module

public import Diameter.Divide.Faces

@[expose] public section

/-!
# Lifting walks through the split edges
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}
open Multiple
variable {W : Nat} {w : D → Nat} {u v : V} {l : Int}

def stepPrice (m w : D → Nat) (W : Nat) (d : D) (i : Nat) : Int :=
  if i < m d then (W : Int) else ↑(w d % W)

def price (m w : D → Nat) (W : Nat) : Flag m → Int
  | .inl d => stepPrice m w W d 0
  | .inr (c,true) => stepPrice m w W c.val.1 (c.val.2+1)
  | .inr (_,false) => 0

theorem price_in (w : D → Nat) (W : Nat) (b : i ≤ m d) :
    price m w W (inward d i b) = stepPrice m w W d i := by cases i <;> rfl

theorem center_price (m w : D → Nat) (W : Nat) (d : D) :
    price m w W (atCenter m d) = (↑(w d % W) : Int) := by
  rw [atCenter,price_in,stepPrice,ite_eq_right (Nat.lt_irrefl _)]

theorem segment_price (w : D → Nat) (W : Nat) (b : i < m d) (h : i ≤ m d) :
    price m w W (inward d i h) = (W : Int) := by
  rw [price_in,stepPrice,ite_eq_left b]

theorem nonnegative (m w : D → Nat) (W : Nat) (x : Flag m) : 0 ≤ price m w W x := by
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rw [price_in,stepPrice]
    split <;> exact Int.natCast_nonneg _
  exact Int.le_refl _

theorem bounded (m w : D → Nat) (p : 0 < W) (x : Flag m) : price m w W x ≤ (W : Int) := by
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rw [price_in,stepPrice]
    split
    · exact Int.le_refl _
    exact Int.ofNat_le.mpr (Nat.le_of_lt (Nat.mod_lt _ p))
  exact Int.natCast_nonneg _

abbrev graph (A : Layout V D) (m w : D → Nat) (W : Nat) :=
  network (edgeMap A m) (price m w W)

theorem depart (A : Layout V D) (w : D → Nat) (W : Nat) (b : i ≤ m d) :
    Walk (graph A m w W) (.inl (A.vertex d)) (point A d i b) 0 := by
  induction i with
  | zero => exact .nil _
  | succ j ih =>
    have t : graph A m w W (point A d j (Nat.le_of_lt b)) (point A d (j+1) b) 0 :=
      ⟨outward d j b,rfl,rfl,rfl⟩
    exact (ih _).append (.one t)

theorem reach_dummy (A : Layout V D) (w : D → Nat) (W : Nat) (x : Node V m) :
    Walk (graph A m w W) (.inl (home A x)) x 0 := by
  rcases x with v|⟨⟨d,i⟩,b⟩
  · exact .nil _
  exact depart A w W (d:=d) (i:=i+1) b

theorem arrive (A : Layout V D) (w : D → Nat) (W : Nat) (b : i ≤ m d) :
    Walk (graph A m w W) (point A d i b) (.inl (A.vertex d)) (↑(i*W) : Int) := by
  induction i with
  | zero => rw [Nat.zero_mul,Int.natCast_zero];exact .nil _
  | succ j ih =>
    have t : graph A m w W (point A d (j+1) b) (point A d j (Nat.le_of_lt b)) (W : Int) :=
      ⟨inward d j (Nat.le_of_lt b),congrArg _ (within b _),rfl,segment_price w W b _⟩
    rw [Nat.succ_mul,Nat.add_comm (j*W) W,Int.natCast_add]
    exact .step t (ih _)

def Counts (m w : D → Nat) (W : Nat) := ∀ d, w d = w d % W + m d * W

theorem counts (w : D → Nat) (W : Nat) : Counts (fun d => w d / W) w W := by
  intro d
  rw [Nat.mul_comm, Nat.mod_add_div]

variable (c : Counts m w W)
include c

theorem replace (A : Layout V D) (d : D) :
    Walk (graph A m w W) (.inl (A.End d)) (.inl (A.vertex d)) (w d : Int) := by
  have t : graph A m w W (point A (A.rev d) _ (Nat.le_refl _))
      (point A d _ (Nat.le_refl _)) (↑(w d % W) : Int) :=
    ⟨atCenter m d,congrArg _ (middle A m d),rfl,center_price ..⟩
  have a := depart A w W (Nat.le_refl (m (A.rev d)))
  have b := arrive A w W (Nat.le_refl (m d))
  rw [c d,Int.natCast_add,←Int.zero_add (↑(w d % W)+↑(m d*W))]
  exact a.append (.step t b)

theorem include_walk (p : Walk (network A (fun d => (w d : Int))) u v l) :
    Walk (graph A m w W) (.inl u) (.inl v) l := by
  induction p with
  | nil => exact .nil _
  | step e _ ih =>
    obtain ⟨d,rfl,rfl,rfl⟩ := e
    exact (replace c A d).append ih

end Diameter.Divide
