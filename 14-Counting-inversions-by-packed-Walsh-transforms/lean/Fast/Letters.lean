module

public import Fast.Rank

@[expose] public section
namespace Fast.Letters
open Mat

abbrev Label (l q : ℕ) := Fin l → Fin q
abbrev Slot (l q : ℕ) := Fin l × Fin q
abbrev Split (l q : ℕ) := Slot l q → Bool

variable {l q : ℕ}

/-- Slots with the same letter, and an arbitrary two-coloring of all slots. -/
def common (v w : Label l q) := Finset.univ.filter fun i => v i = w i

def Separates (b : Split l q) (v w : Label l q) :=
  ∀ i, v i ≠ w i → b (i,v i) = true ∧ b (i,w i) = false

def dir (v : Label l q) : Bits (Option (Slot l q))
  | none => 0
  | some (i,a) => if a = v i then 1 else 0

def same (s : Finset (Fin l)) (v : Label l q) : Bits (Option (Slot l q))
  | none => 0
  | some (i,a) => if i ∈ s then dir v (some (i,a)) else 0

def color (s : Finset (Fin l)) (b : Split l q) (d : Slot l q) :=
  decide (d.1 ∉ s) && b d

/-- The reserved bit makes the selector isotropic. -/
def pick (s : Finset (Fin l)) (b : Split l q) : Bits (Option (Slot l q))
  | none => ∑ d, if color s b d then 1 else 0
  | some d => if color s b d then 1 else 0

def mask (s : Finset (Fin l)) (b : Split l q) : Mask (Slot l q)
  | none => true
  | some d => !(color s b d)

theorem bit_nat_zero {a : ℕ} (ha : a % 2 = 0) : (a:Bit) = 0 := by
  rw [show a = 2*(a/2) by omega,Nat.cast_mul,Nat.cast_ofNat,show (2:Bit)=0 by decide,zero_mul]

theorem bit_nat_one {a : ℕ} (ha : a % 2 = 1) : (a:Bit) = 1 := by
  rw [show a = 2*(a/2)+1 by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      show (2:Bit)=0 by decide,zero_mul,zero_add,Nat.cast_one]

theorem dot_dir (v : Label l q) (x : Bits (Option (Slot l q))) :
    dot x (dir v) = ∑ i, x (some (i, v i)) := by
  simp [dot,Fintype.sum_option,dir,Fintype.sum_prod_type,mul_ite]

theorem norm_dir (hl : l%2=1) (v : Label l q) : dot (dir v) (dir v) = 1 := by
  simp [dot_dir,dir,bit_nat_one hl]

def change (hl : l%2=1) (v : Label l q) : Rot (Slot l q) :=
  Ortho.point none (dir v) (norm_dir hl v)

theorem same_eq {s : Finset (Fin l)} {v w : Label l q} (hs : s = common v w) :
    same s v = same s w := by
  funext d
  match d with
  | none => rfl
  | some (i,a) =>
    by_cases h : i ∈ s
    · have e : v i = w i := (Finset.mem_filter.mp (hs ▸ h : i ∈ common v w)).2
      simp [same,dir,e]
    · simp [same,h]

theorem norm_same (s : Finset (Fin l)) (v : Label l q) :
    dot (same s v) (same s v) = s.card ∧ dot (same s v) (dir v) = s.card := by
  have h : dot (same s v) (dir v) = s.card := by
    simp [dot_dir,same,dir]
  refine ⟨?_,h⟩
  rw [← h]
  apply Fintype.sum_congr
  rintro (_|⟨i,a⟩)
  · rfl
  · by_cases e : i ∈ s <;> simp [same,e]

theorem norm_pick (s : Finset (Fin l)) (b : Split l q) : dot (pick s b) (pick s b) = 0 := by
  have e (a : Bit) : a*a = a := by rcases bit_alt a with rfl|rfl <;> simp
  simp only [dot,e,Fintype.sum_option,pick,bit_twice]

theorem pick_same (s : Finset (Fin l)) (b : Split l q) (v : Label l q) :
    dot (pick s b) (same s v) = 0 := by
  apply Finset.sum_eq_zero
  rintro (_|⟨i,a⟩) _
  · simp [same]
  · by_cases h : i ∈ s <;> simp [same,pick,color,h]

theorem pick_src {s : Finset (Fin l)} {b : Split l q} {v w : Label l q}
    (hl : l%2=1) (hs : s = common v w) (he : s.card%2=0) (h : Separates b v w) :
    dot (pick s b) (dir v) = 1 := by
  rw [dot_dir]
  have e : ∀ i, pick s b (some (i,v i)) = if i ∉ s then 1 else 0 := by
    intro i
    by_cases hi : i ∈ s
    · simp [pick,color,hi]
    · have ne : v i ≠ w i := by simpa [hs,common] using hi
      simp [pick,color,hi,(h i ne).1]
  simp only [e,Finset.sum_boole]
  apply bit_nat_one
  have hcard := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i ∈ s)
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at hcard
  omega

theorem pick_dst {s : Finset (Fin l)} {b : Split l q} {v w : Label l q}
    (hs : s = common v w) (h : Separates b v w) :
    dot (pick s b) (dir w) = 0 := by
  rw [dot_dir]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [pick,color,hi]
  · have ne : v i ≠ w i := by simpa [hs,common] using hi
    simp [pick,color,(h i ne).2]

def align (s : Finset (Fin l)) (b : Split l q) (v : Label l q) : Rot (Slot l q) :=
  if h : s.card%2=0 then
    Ortho.shear (pick s b) (same s v) (norm_pick s b)
      ((norm_same s v).1.trans (bit_nat_zero h)) (pick_same s b v)
  else Ortho.reflect 0 (zero_dot _)

theorem align_eq {s : Finset (Fin l)} {v w : Label l q} (hs : s = common v w) (b : Split l q) :
    align s b v = align s b w := by
  unfold align
  split
  · congr 1
    exact same_eq hs
  · rfl

theorem align_apply (hl : l%2=1) {s : Finset (Fin l)} (he : s.card%2=0)
    (b : Split l q) (v : Label l q) :
    ((change hl v).trans (align s b v)).e (unitBit none) =
      dir v + vmul (dot (pick s b) (dir v)) (same s v) := by
  change (align s b v).e ((change hl v).e (unitBit none)) = _
  rw [change,Ortho.point_apply none (dir v) (norm_dir hl v) rfl,align,dite_eq_left he]
  change dir v + (_ + vmul (dot (same s v) (dir v)) (pick s b)) = _
  rw [(norm_same s v).2,bit_nat_zero he,vzero,add_zero]

def aligned {F : Type} [Field F] (hl : l%2=1) (s : Finset (Fin l)) (b : Split l q)
    (a : Mat F (Label l q) (Label l q))
    (h : ∀ w v, a w v ≠ 0 → s = common v w ∧ s.card%2=0 ∧ Separates b v w) :
    Aligned (change hl) a where
  mask := mask s b
  align := align s b
  good := by
    intro w v hw
    obtain ⟨hs,he,hb⟩ := h w v hw
    refine ⟨align_eq hs b,?_,?_⟩
    · rintro d hd
      rw [align_apply hl he,pick_src hl hs he hb,vone]
      match d with
      | none => rfl
      | some (i,x) =>
        by_cases hi : i ∈ s
        · simp [same,hi]
        have ne : v i ≠ w i := by simpa [hs,common] using hi
        have hx : x ≠ v i := by
          intro e; subst x; simp [mask,color,hi,(hb i ne).1] at hd
        simp [same,hi,dir,hx]
    · rintro d hd
      rw [align_apply hl he,pick_dst hs hb,vzero,add_zero]
      match d with
      | none => rfl
      | some (i,x) =>
        have hx : x ≠ w i := by
          intro e; subst x
          by_cases hi : i ∈ s
          · simp [mask,color,hi] at hd
          have ne : v i ≠ w i := by simpa [hs,common] using hi
          simp [mask,color,(hb i ne).2] at hd
        simp [dir,hx]

end Fast.Letters
