module

public import Diameter.Phase.Batch

@[expose] public section

/-!
# Parallel searches for a cap through one vertex

For each source x maximize min(Z x y, a x + b y). A single
label-restricted maximum per source per level suffices. Empty
restrictions need only be represented correctly at thresholds
at least -2L.
-/

namespace Diameter.Hub

variable {X : Type} {L i k : Nat} {Z : X → X → Int} {a b : X → Int}
    {x : X} {M U t : Int}

def bucket (L : Nat) (b : X → Int) (i : Nat) (y : X) :=
  (b y + (L : Int)).toNat / 2^i

def floorAt (L i k : Nat) (v : Int) := v + (↑(k*2^i) : Int) - L

def right (k : Nat) := 2*k+1

def choose (k : Nat) (M floor : Int) :=
  if floor ≤ M then right k else 2*k

def Wins (L : Nat) (Z : X → X → Int) (b : X → Int) (x : X)
    (i k : Nat) (M : Int) :=
  ∀ t, -2*(L : Int) ≤ t → (t ≤ M ↔ ∃ y, bucket L b i y = k ∧ t ≤ Z x y)

def Best (L : Nat) (Z : X → X → Int) (a b : X → Int) (x : X)
    (i k : Nat) (U : Int) :=
  ∀ t, -2*(L : Int) ≤ t →
    (t ≤ U ↔ ∃ y, bucket L b i y = k ∧ t ≤ Z x y ∧ t ≤ a x + b y)

theorem splits (y : X) :
    bucket L b (i+1) y = k ↔ bucket L b i y = 2*k ∨ bucket L b i y = right k := by
  unfold bucket right
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
  omega

theorem point (lo : ∀ y, -(L : Int) ≤ b y) (w : Wins L Z b x 0 k M) :
    Best L Z a b x 0 k (min M (floorAt L 0 k (a x))) := by
  intro t u
  have eq (y) (hy : bucket L b 0 y = k) : floorAt L 0 k (a x) = a x + b y := by
    have := lo y
    simp only [bucket,Nat.pow_zero,Nat.div_one] at hy
    simp only [floorAt,Nat.pow_zero,Nat.mul_one]
    omega
  rw [Int.le_min,w t u]
  constructor
  · rintro ⟨⟨y,h,c⟩,s⟩
    exact ⟨y,h,c,eq y h ▸ s⟩
  rintro ⟨y,h,c,s⟩
  exact ⟨⟨y,h,c⟩,by rw [eq y h];exact s⟩

theorem combine (lb : ∀ y, -(L : Int) ≤ b y)
    (w : Wins L Z b x i (right k) M)
    (child : Best L Z a b x i (choose k M (floorAt L i (right k) (a x))) U) :
    Best L Z a b x (i+1) k (max U (min M (floorAt L i (right k) (a x)))) := by
  let m := floorAt L i (right k) (a x)
  have cut (y : X) : m ≤ a x + b y ↔ right k ≤ bucket L b i y := by
    unfold bucket m floorAt
    rw [Nat.le_div_iff_mul_le (by exact Nat.two_pow_pos _)]
    have := lb y
    omega
  intro t ht
  change t ≤ max U (min M m) ↔ _
  have mx (v : Int) : t ≤ max U v ↔ t ≤ U ∨ t ≤ v := by omega
  rw [mx,Int.le_min,child t ht,w t ht]
  constructor
  · rintro (⟨y,h,c,s⟩|⟨⟨y,h,c⟩,u⟩)
    · refine ⟨y,(splits y).mpr ?_,c,s⟩
      rw [h]
      unfold choose
      split
      · exact .inr rfl
      exact .inl rfl
    exact ⟨y,(splits y).mpr (.inr h),c,Int.le_trans u ((cut y).mpr (Nat.le_of_eq h.symm))⟩
  rintro ⟨y,h,c,s⟩
  by_cases g : m ≤ M
  · rcases (splits y).mp h with e|e
    · have d : ¬ m ≤ a x + b y := by rw [cut,e]; unfold right;omega
      exact .inr ⟨(w t ht).mp (by omega),by omega⟩
    exact .inl ⟨y,by rw [e,choose,ite_eq_left g],c,s⟩
  rcases (splits y).mp h with e|e
  · exact .inl ⟨y,by rw [e,choose,ite_eq_right g],c,s⟩
  have j := (w t ht).mpr ⟨y,e,c⟩
  exact .inr ⟨⟨y,e,c⟩,by omega⟩

end Diameter.Hub
