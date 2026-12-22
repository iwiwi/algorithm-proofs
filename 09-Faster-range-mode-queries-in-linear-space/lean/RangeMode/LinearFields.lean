module

public import RangeMode.Rounding
public import RangeMode.Fields

@[expose] public section

/-! Explicit bounds for all stored fields, including the packed strings,
with full-width original keys. -/
namespace RangeMode.Linear
open Thin

theorem endBound (A : List Nat) (j : Nat) : Positions.endAt A j ≤ A.length+1 := by
  have ht : ∀ x k, Threshold.reach x k A ≤ A.length+1 := by
    intro x k
    induction A generalizing k with
    | nil => cases k <;> simp [Threshold.reach]
    | cons y ys ih =>
      cases k with
      | zero => simp [Threshold.reach]
      | succ k =>
        have hx := ih (if y=x then k else k+1)
        rw [Threshold.reach,List.length_cons]
        omega
  exact ht _ _

theorem positionFields {A : List Nat} {M : Nat} (hn : A.length+1 < M)
    (keys : ∀ x ∈ A, x < M) : Unsigned (Positions.write A) (Positions.words A.length) M := by
  apply unsigned_append
  · intro i hi
    have ht := keys _ (List.getElem_mem hi)
    dsimp only
    rw [Positions.key_eq hi]
    omega
  apply unsigned_append
  · intro i _
    have h := Positions.fits A (Positions.key A i)
    dsimp only
    omega
  apply unsigned_append
  · intro i _
    have h := Positions.fits A (Positions.key A i)
    dsimp only
    omega
  apply unsigned_append
  · intro i hi
    have h := Positions.fits A (Positions.key A i)
    have hu := Positions.ord_lt hi
    dsimp only
    omega
  · intro j _
    have h := endBound A j
    dsimp only
    omega

theorem rowFields {s L M : Nat} (hs : s+1 < M) (hl : 2^L ≤ M) (f : Nat → Nat) :
    Unsigned (Unary.write s L f) (Unary.slots s L) M := by
  apply unsigned_append
  · intro i _
    have h := Unary.rank_bounds s f (i*L)
    dsimp only; omega
  · intro i _
    have h := Unary.chunk_lt s f L (i*L)
    dsimp only; omega

theorem Scale.fields {A : List Nat} {g b L M : Nat} (h : Scale A.length g b L)
    (hM : 2^L+1 < M) (keys : ∀ x ∈ A, x < M) :
    Unsigned (build A g b L) (body A.length g b L) M := by
  have hn := h.low
  have hp := h.split
  have hg : 2^g ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  apply unsigned_append (positionFields (by omega) keys)
  apply unsigned_append
  · intro k _
    have hu := palette_fields (g := g) (by omega : 0 < M) keys k
    dsimp only; omega
  apply unsigned_append
  · apply unsigned_pack
    intro k _ j _
    have hu := (List.take_sublist (j*2^b) A).count_le (palette A g k)
    have hv := Positions.fits A (palette A g k)
    dsimp only; omega
  · apply unsigned_pack
    intro i _
    exact rowFields (by omega) (by omega) _

def image (A : List Nat) (g b L i : Nat) : Nat :=
  if i < body A.length g b L then (build A g b L i).toNat else 0

def access (img : Nat → Nat) : Mem := fun i => (img i : Int)

theorem Scale.image_spec {A : List Nat} {g b L M : Nat} (h : Scale A.length g b L)
    (hM : 2^L+1 < M) (keys : ∀ x ∈ A, x < M) :
    (∀ i, image A g b L i < M) ∧
    (∀ i, body A.length g b L ≤ i → image A g b L i = 0) ∧
    Agrees (body A.length g b L) (access (image A g b L)) (build A g b L) := by
  have hh := h.fields hM keys
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold image
    split
    · have ht := hh i (by assumption); omega
    · exact Nat.zero_lt_of_lt hM
  · intro i hi
    exact ite_eq_right (Nat.not_lt.mpr hi)
  · intro i hi
    simp only [access,image,ite_eq_left hi,Int.toNat_of_nonneg (hh i hi).1]

end RangeMode.Linear
