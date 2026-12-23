module

public import Diameter.RowOrder

@[expose] public section

/-!
# Normalization windows in a block with monotone heavy pairs

The short-gap mass between ordered heavy types is a difference of two
scalar keys. A window can be a bin of that scalar. For controlling the
number of normalizations it is enough to look at the two extreme types
of the bin, by monotonicity of every intermediate difference.
-/

namespace Diameter.Window

open Planar.Credit Planar.QCircuit

variable {X : Type} {v : X → Nat → Int} {x y z : X} {I : Segment} {i j : Nat}

def delta (v : X → Nat → Int) (x : X) (i : Nat) := v x (i+1) - v x i

def Inside (I : Segment) (i : Nat) := I.lo ≤ i ∧ i < I.hi

def Ordered (v : X → Nat → Int) (I : Segment) (x y : X) :=
  I.Rising (diff v x y)

theorem Ordered.self (v : X → Nat → Int) (I : Segment) (x : X) : Ordered v I x x := by
  intro i j _ _ _
  simp [diff]

theorem Ordered.trans (l : Ordered v I x y) (r : Ordered v I y z) : Ordered v I x z := by
  intro i j a b c
  have := l i j a b c
  have := r i j a b c
  unfold diff at *
  omega

theorem Ordered.step (ord : Ordered v I x y) (ok : Inside I i) : delta v y i ≤ delta v x i := by
  have h := ord i (i+1) ok.1 (by omega) ok.2
  unfold diff at h
  unfold delta
  omega

def endpoint (v : X → Nat → Int) (I : Segment) (x : X) := v x I.hi - v x I.lo

theorem heavy_order (good : ¬I.Turns (diff v x y)) (ge : endpoint v I y ≤ endpoint v I x) :
    Ordered v I x y := by
  apply Segment.ends_rise good
  unfold diff; unfold endpoint at ge
  omega

theorem same_endpoint (good : ¬I.Turns (diff v x y)) (e : endpoint v I y = endpoint v I x) :
    SameType I v x y := by
  unfold endpoint at e
  intro i hi
  have := Segment.fixed_by_ends (d:=diff v x y) good (by unfold diff; omega) hi
  unfold diff at this
  omega

/-- A first minimum among the positions allowed by P. -/
def First (v : X → Nat → Int) (w : Nat → Int) (P : Nat → Prop) (x : X) (i : Nat) :=
  P i ∧ ∀ j, P j → v x i + w i ≤ v x j + w j ∧
    (j < i → v x i + w i < v x j + w j)

theorem monotone_choice {P : Nat → Prop} {w : Nat → Int} (loc : ∀ i, P i → I.In i)
    (ord : Ordered v I x y) (left : First v w P x i) (right : First v w P y j) :
    i ≤ j := by
  by_cases bad : j < i
  · have := (left.2 j right.1).2 bad
    have := (right.2 i left.1).1
    have r := ord j i (loc _ right.1).1 (by omega) (loc _ left.1).2
    unfold diff at r
    omega
  omega

/-- Shift the short increments by a common bound before taking the sum. -/
def mass (v : X → Nat → Int) (b : Nat) (short : List Nat) (x : X) :=
  total (fun i => (delta v x i + (b : Int)).toNat) short

def Smooth (v : X → Nat → Int) (b : Nat) (short : List Nat) (x : X) :=
  total (fun i => (delta v x i).natAbs) short ≤ b

def moved (v : X → Nat → Int) (x y : X) (i : Nat) :=
  if delta v x i = delta v y i then 0 else 1

variable {b J : Nat} {short : List Nat}

theorem Smooth.each (bounded : Smooth v b short x) (i : Nat) (hi : i ∈ short) :
    (delta v x i).natAbs ≤ b := by
  apply Nat.le_trans _ bounded
  clear bounded
  induction short with
  | nil => contradiction
  | cons j js ih =>
    rw [total]
    rcases List.mem_cons.mp hi with e|m
    · subst j; omega
    have := ih m
    omega

theorem sides (v : X → Nat → Int) (x : X) (b : Nat) (short : List Nat) :
    mass v b short x ≤ b*short.length + total (fun i => (delta v x i).natAbs) short ∧
    b*short.length ≤ mass v b short x + total (fun i => (delta v x i).natAbs) short := by
  induction short <;> simp only [mass,total,List.length_cons,List.length_nil,
    Nat.mul_zero,Nat.mul_succ] at * <;> omega

theorem mass_le (bounded : Smooth v b short x) :
    mass v b short x ≤ b*short.length + b ∧ b*short.length ≤ mass v b short x + b := by
  have := sides v x b short
  unfold Smooth at bounded
  omega

theorem mass_charge (ord : Ordered v I x y) (loc : ∀ i ∈ short, Inside I i)
    (ay : Smooth v b short y) :
    mass v b short y + total (moved v x y) short ≤ mass v b short x := by
  unfold mass
  rw [←total_add]
  apply total_le
  intro i hi
  have := ay.each i hi
  have := ord.step (loc i hi)
  unfold moved
  split <;> omega

theorem mass_mono (ord : Ordered v I x y) (loc : ∀ i ∈ short, Inside I i) (b : Nat) :
    mass v b short y ≤ mass v b short x := by
  apply total_le
  intro i h
  have := ord.step (loc i h)
  omega

/-- Bin numbers increase along the ordered list. The use of truncated
subtraction makes this definition total even outside the input bounds. -/
def bin (v : X → Nat → Int) (b J : Nat) (short : List Nat) (x : X) :=
  min (2*b) (b*short.length+b - mass v b short x) / J

theorem bin_le (v : X → Nat → Int) (b J : Nat) (short : List Nat) (x : X) :
    bin v b J short x ≤ (2*b)/J :=
  Nat.div_le_div_right (Nat.min_le_left ..)

theorem bin_mono (ord : Ordered v I x y) (loc : ∀ i ∈ short, Inside I i) :
    bin v b J short x ≤ bin v b J short y :=
  Nat.div_le_div_right (by have := mass_mono ord loc b; omega)

theorem bin_gap {x y J : Nat} (pos : 0 < J) (same : x/J = y/J) : y < x+J := by
  have lo := Nat.div_mul_le_self x J
  have hi := Nat.mod_lt y pos
  have eq := Nat.mod_add_div y J
  rw [←same,Nat.mul_comm J] at eq
  omega

/-- The total number of changes on short gaps in the window is below J. -/
theorem changes_lt (ord : Ordered v I x y) (loc : ∀ i ∈ short, Inside I i)
    (ax : Smooth v b short x) (ay : Smooth v b short y)
    (pos : 0 < J) (same : bin v b J short x = bin v b J short y) :
    total (moved v x y) short < J := by
  have := mass_charge ord loc ay
  have := mass_le ax
  have := mass_le ay
  have := bin_gap pos same
  omega

/-- If the two extreme types of a bin have identical increments,
every type of that bin agrees there. -/
theorem squeeze (left : Ordered v I x y) (right : Ordered v I y z)
    (within : Inside I i) (stable : moved v x z i = 0) :
    delta v y i = delta v x i := by
  have := left.step within
  have := right.step within
  unfold moved at stable
  split at stable <;> omega

theorem stable_relative (left : Ordered v I x y) (right : Ordered v I y z)
    (lo : I.lo ≤ i) (endp : j ≤ I.hi) (le : i ≤ j)
    (stable : ∀ t, i ≤ t → t < j → moved v x z t = 0) :
    v y j - v x j = v y i - v x i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; rfl
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; rfl
    have ij : i ≤ j := by omega
    have prev := ih (by omega) ij (by intro t a b; exact stable t a (by omega))
    have step := squeeze left right ⟨by omega,by omega⟩ (stable j ij (by omega))
    unfold delta at step
    omega

/-- A constant option uses the singleton normalization at i. Only
the last term depends on which particular pattern is queried. -/
theorem constant_option {K : Nat → Prop} {w : Nat → Int} {g : Int}
    (left : Ordered v I x y) (right : Ordered v I y z)
    (lo : I.lo ≤ i) (top : j ≤ I.hi)
    (loc : ∀ t, K t → i ≤ t ∧ t ≤ j)
    (stable : ∀ t, i ≤ t → t < j → moved v x z t = 0)
    (base : MinimumOn (v x) w K g) :
    MinimumOn (v y) w K (v y i - v x i + g) := by
  have eq (t) (m : K t) : v y t - v x t = v y i - v x i := by
    obtain ⟨a,b⟩ := loc t m
    exact stable_relative left right lo (by omega) a
      (fun s l r => stable s l (by omega))
  obtain ⟨⟨p,m,e⟩,all⟩ := base
  exact ⟨⟨p,m,by have := eq p m; omega⟩,fun t h => by have := eq t h; have := all t h; omega⟩

end Diameter.Window
