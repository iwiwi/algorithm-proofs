module
public import Planar.SRecapture

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Reporting Credit
open scoped Classical

/-- A section of one boundary and its possible sites. Only the scores at
    positions below n are used. The offsets may depend on the target. -/
structure Profile where
  A : Type
  e : A → Nat
  inj : ∀ x y, e x = e y → x = y
  L : List A
  n : Nat
  cap : Nat
  d : Nat → A → Nat
  bounded : ∀ i x, x ∈ L → d i x ≤ cap
  shape : ∀ x y, x ∈ L → y ∈ L → Circular (fun i => (d i x : Int)-d i y) n

namespace Profile
variable (a : Profile) (x y : a.A) (i : Nat)
abbrev b := a.L.length
abbrev Offset := a.A → Nat
def fits (t : a.Offset) := ∀ x ∈ a.L, t x ≤ a.cap
def gap (x y : a.A) (i : Nat) : Int := (a.d i x : Int)-a.d i y
def inv (x y : a.A) (i : Nat) := a.cap+a.d i y-a.d i x
def pivot := Choice.winner (fun _ => True) (a.inv x y) 0 (List.range a.n)
def dual (x : a.A) := sparse a.e (fun y => nat (a.pivot x y)) a.L
def cache := sparse a.e a.dual a.L

theorem pivot_cap : a.pivot x y ≤ a.n := by
  rcases (Choice.wins (fun _ => True) (a.inv x y) 0 trivial (List.range a.n)).2.1 with q|q
  · rw [pivot,q];exact Nat.zero_le _
  exact Nat.le_of_lt (List.mem_range.mp q)

theorem least (h : 0 < a.n) (m : x ∈ a.L) :
    Least (a.gap x y) a.n (a.pivot x y) := by
  obtain ⟨_,q,_,w⟩ := Choice.wins (fun _ => True) (a.inv x y) 0 trivial (List.range a.n)
  constructor
  · rcases q with q|q
    · rw [pivot,q];exact h
    · exact List.mem_range.mp q
  intro i k
  have r : a.inv x y i ≤ a.inv x y (a.pivot x y) := w i (List.mem_range.mpr k) trivial
  have := a.bounded i x m
  have := a.bounded (a.pivot x y) x m
  unfold gap;unfold inv at r;omega

variable (t : a.Offset) (l r : Nat)

def cost (i : Nat) (x : a.A) := a.d i x + t x
def advantage (i : Nat) (x : a.A) := 2*a.cap - a.cost t i x
def best (h : a.L ≠ []) (i : Nat) :=
  Choice.winner (fun _ => True) (a.advantage t i) (a.L.head h) a.L

theorem best_mem (h : a.L ≠ []) : a.best t h i ∈ a.L := by
  rcases (Choice.wins (fun _ => True) (a.advantage t i) (a.L.head h) trivial a.L).2.1 with q|q
  · rw [best,q];exact List.head_mem _
  · exact q

theorem best_le (h : a.L ≠ []) (fit : a.fits t) (m : x ∈ a.L) :
    a.cost t i (a.best t h i) ≤ a.cost t i x := by
  have u : a.advantage t i x ≤ a.advantage t i (a.best t h i) :=
    (Choice.wins (fun _ => True) (a.advantage t i) (a.L.head h) trivial a.L).2.2.2 _ m trivial
  have q (x) (m : x ∈ a.L) : a.cost t i x ≤ 2*a.cap := by
    have := a.bounded i x m;have := fit x m;unfold cost;omega
  have := q x m
  have := q _ (a.best_mem i t h)
  unfold advantage at u;omega

def beats (x y : a.A) (l r : Nat) :=
  a.cost t l x ≤ a.cost t l y ∧ a.cost t (r-1) x ≤ a.cost t (r-1) y ∧
    (l ≤ a.pivot y x → a.pivot y x < r → a.cost t (a.pivot y x) x ≤ a.cost t (a.pivot y x) y)

theorem beats_iff (mx : x ∈ a.L) (my : y ∈ a.L) (u : l < r) (b : r ≤ a.n) :
    a.beats t x y l r ↔ ∀ i, l ≤ i → i < r → a.cost t i x ≤ a.cost t i y := by
  refine ⟨?_,fun g => ⟨g l (Nat.le_refl _) u,g (r-1) (by omega) (by omega),g _⟩⟩
  rintro ⟨p,q,v⟩ i w z
  apply Nat.le_of_not_lt
  intro no
  have f := a.least y x (by omega) my
  have h := f.2 i (by omega)
  unfold cost at p q v no
  have left : a.gap y x i < a.gap y x l := by unfold gap;omega
  have right : a.gap y x i < a.gap y x (r-1) := by unfold gap;omega
  obtain ⟨j,k⟩ := hidden_min (a.shape y x my mx) f w (by omega) (by omega) left right
  have := v (by omega) (by omega)
  unfold gap at h;omega

def whole (h : a.L ≠ []) (l r : Nat) := ∀ y ∈ a.L, a.beats t (a.best t h l) y l r

theorem whole_iff (h : a.L ≠ []) (u : l < r) (b : r ≤ a.n) :
    a.whole t h l r ↔ ∀ y ∈ a.L, ∀ i, l ≤ i → i < r →
      a.cost t i (a.best t h l) ≤ a.cost t i y :=
  forall_congr' fun _ => forall_congr' fun m => a.beats_iff _ _ t _ _ (a.best_mem ..) m u b

def value (i : Nat) := Minimum.fold a.cap (a.cost t i) a.L
theorem value_le : a.value t i ≤ a.cap := Minimum.capped ..
theorem value_of (p : x ∈ a.L) (h : ∀ y ∈ a.L, a.cost t i x ≤ a.cost t i y) :
    a.value t i = min a.cap (a.cost t i x) := by
  refine Nat.le_antisymm (Nat.le_min.mpr ⟨a.value_le i t,Minimum.below _ _ p⟩) ?_
  exact Minimum.limit (Nat.min_le_left ..) (fun y m => Nat.le_trans (Nat.min_le_right ..) (h y m))

end Profile
end Planar.SCPU
