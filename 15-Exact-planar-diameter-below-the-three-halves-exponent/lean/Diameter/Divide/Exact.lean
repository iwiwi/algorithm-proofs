module

public import Diameter.Divide.Lengths

@[expose] public section

/-!
# Preventing shortcuts and spurious farthest targets
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}
open Multiple
variable {W : Nat} {w : D → Nat} {u v : V} {l : Int}

variable {δ : V → V → Int} {δ' : Node V m → Node V m → Int}

def extend (A : Layout V D) (w : D → Nat) (W : Nat) (g : V → Int) : Node V m → Int
  | .inl v => g v
  | .inr c =>
    let d := c.val.1
    min (g (A.vertex d)) (g (A.End d) + w d - ↑((c.val.2+1)*W))

variable (c : Counts m w W) (S : A.Valid face)
  (g : V → Int) (good : ∀ d, g (A.vertex d) ≤ g (A.End d) + w d)

include good

theorem along (b : i ≤ m d) (W : Nat) :
    extend A w W g (point A d i b) =
      min (g (A.vertex d)) (g (A.End d) + w d - ↑(i*W)) := by
  cases i with
  | zero => rw [Nat.zero_mul,Int.natCast_zero,Int.sub_zero,Int.min_eq_left (good d)]; rfl
  | succ j => rfl

theorem monotone (b : i < m d) (W : Nat) :
    let l := extend A w W g (point A d i (Nat.le_of_lt b))
    let r := extend A w W g (point A d (i+1) b)
    r ≤ l ∧ l ≤ r + W := by
  rw [along g good,along g good,Nat.succ_mul,Int.natCast_add]
  dsimp only
  omega

include c S

theorem at_joint (d : D) :
    extend A w W g (point A d _ (Nat.le_refl (m d))) ≤
      extend A w W g (point A (A.rev d) _ (Nat.le_refl (m (A.rev d)))) + ↑(w d % W) := by
  rw [along g good,along g good,Layout.End,Layout.End,S.dual]
  have l := c d
  have r := c (A.rev d)
  omega

theorem feasible (x y : Node V m) (l : Int) (e : graph A m w W x y l) :
    extend A w W g y ≤ extend A w W g x + l := by
  obtain ⟨v,rfl,rfl,rfl⟩ := e
  unfold Layout.End
  rcases splitFlag v with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rcases Nat.eq_or_lt_of_le b with rfl|l
    · rw [show inward d (m d) b = atCenter m d from rfl,middle,center_price]
      exact at_joint c S g good d
    rw [within l,segment_price w W l]
    exact (monotone g good l W).2
  rw [opposite_out,show price m w W (outward d i b) = 0 from rfl,Int.add_zero]
  exact (monotone g good b W).1

theorem walk {x y : Node V m} (p : Walk (graph A m w W) x y l) :
    extend A w W g y ≤ extend A w W g x + l := by
  induction p with
  | nil => omega
  | step e _ ih => have := feasible c S g good _ _ _ e; omega

omit good in
theorem exact (a : Realizes (network A (fun d => (w d : Int))) δ)
    (b : Realizes (graph A m w W) δ') (x y : V) : δ' (.inl x) (.inl y) = δ x y := by
  have h (d) : δ x (A.vertex d) ≤ δ x (A.End d)+w d :=
    a.walk (.one ⟨d,rfl,rfl,rfl⟩) _
  have t := walk c S (δ x) h (b (.inl x) (.inl y)).1
  change δ x y ≤ δ x x + _ at t
  rw [a.self,Int.zero_add] at t
  exact Int.le_antisymm ((b _ _).2 _ (include_walk c (a x y).1)) t

omit good in
theorem targets (a : Realizes (network A (fun d => (w d : Int))) δ)
    (b : Realizes (graph A m w W) δ') (r : Reward V) (x : V) (t : Int) :
    (∃ y, t ≤ ((r.along (home A)).fromSource (.inl x)).value y (δ' (.inl x) y)) ↔
    ∃ v, t ≤ (r.fromSource x).value v (δ x v) := by
  constructor
  · rintro ⟨y,h⟩
    have e := b.walk (reach_dummy A w W y) (.inl x)
    rw [Int.add_zero,exact c S a b] at e
    exact ⟨_,Int.le_trans h ((r.fromSource x).nondec (home A y) e)⟩
  rintro ⟨v,h⟩
  exact ⟨.inl v,by rw [exact c S a b];exact h⟩

end Diameter.Divide
