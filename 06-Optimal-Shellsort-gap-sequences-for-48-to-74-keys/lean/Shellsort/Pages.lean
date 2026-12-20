module

public import Shellsort.Board

/-!
# Looking up predecessor values

Subtracting a local digit offset either selects earlier bit positions in
the current word or switches pages and leaves the bit position unchanged.
The data of a page are ten bit planes, with the parity bit first.
-/

@[expose] public section
namespace Shellsort.Grid

open Planes Price Rank

abbrev Book := Nat → Word

def page (F : Book) (t : Nat) : Word := (List.range 10).map fun j => (F t)[j]?.getD 0

def score (F : Book) (s : Nat) := val (s%width) (page F (s/width))

def prior (F : Book) (t r k : Nat) : Word :=
  if r < 6 then (page F t).map (fun a => a <<< (k*strideAt r))
  else page F (t - k*(strideAt r/width))

def choose (x p q r : Word) : Word :=
  muxWord (hi x) (muxWord (lo x) r q) p

theorem page_length (F : Book) (t : Nat) : (page F t).length = 10 := by simp [page]

theorem prior_length (F : Book) (t r k : Nat) : (prior F t r k).length = 10 := by
  unfold prior
  split <;> simp [page_length]

theorem screen {i : Nat} (hi' : i < width) (F : Book) (t : Nat) :
    val i (page F t) = score F (width*t+i) := by
  rw [score,index_mod hi',index_div hi']

theorem shift_val (i k : Nat) (xs : Word) (h : k ≤ i) :
    val i (xs.map (fun a => a <<< k)) = val (i-k) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have he : bit i (a <<< k) = bit (i-k) a := by simp [bit,Nat.testBit_shiftLeft,h]
    rw [List.map_cons,val,ih,he,val]

theorem prior_read {i r k : Nat} (F : Book) (t : Nat) (hi' : i < width)
    (hk : k ≤ digit (width*t+i) r) :
    val i (prior F t r k) = score F (width*t+i-k*strideAt r) := by
  unfold prior
  by_cases hr : r < 6
  · rw [ite_eq_left hr]
    rw [digit,ite_eq_left hr,index_mod hi'] at hk
    have he : k*strideAt r ≤ i :=
      Nat.le_trans (Nat.mul_le_of_le_div _ _ _ hk) (Nat.mod_le _ _)
    rw [shift_val _ _ _ he,screen (i:=i-k*strideAt r) (by omega),
      Nat.add_sub_assoc he]
  · rw [ite_eq_right hr]
    rw [digit,ite_eq_right hr,index_div hi'] at hk
    have ht : k*(strideAt r/width) ≤ t :=
      Nat.mul_le_of_le_div _ _ _ (Nat.le_trans hk (Nat.mod_le _ _))
    have hm : width * (strideAt r / width) = strideAt r := by
      unfold strideAt
      split <;> first | omega | decide
    have he : width*t+i-k*strideAt r = width*(t-k*(strideAt r/width))+i := by
      rw [Nat.mul_sub,← Nat.mul_assoc width k,Nat.mul_comm width k,Nat.mul_assoc k,hm]
      have hb := Nat.mul_le_mul_left width ht
      rw [← Nat.mul_assoc width k,Nat.mul_comm width k,Nat.mul_assoc k,hm] at hb
      omega
    rw [screen hi',he]

theorem choose_read (i : Nat) (x p q r : Word)
    (hp : p.length = 10) (hq : q.length = 10) (hr : r.length = 10)
    (hx : 1 ≤ val i x) (hb : val i x < 4) :
    val i (choose x p q r) =
      if val i x = 1 then val i p else if val i x = 2 then val i q else val i r := by
  unfold choose
  rw [val_muxWord _ _ _ _ (by rw [muxWord_length,hp,hq,hr];rfl),
      val_muxWord _ _ _ _ (hq.trans hr.symm).symm,hi,lo,val_getD,val_getD]
  have : val i x = 1 ∨ val i x = 2 ∨ val i x = 3 := by omega
  rcases this with h|h|h <;> rw [h] <;> rfl

theorem x_below (s r : Nat) : X s r ≤ digit s r := by
  have h : ∀ j : Fin 10, fstDigit j ≤ j.val := by decide +kernel
  exact h ⟨_,digit_small _ _⟩

theorem y_below (s r : Nat) : Y s r ≤ digit s r := Nat.sub_le _ _

theorem fromStart {i r : Nat} (F : Book) (t : Nat) (hi' : i < width)
    (hr : r < 9) (hx : 0 < X (width*t+i) r) :
    val i (choose (fields t fstDigit r) (prior F t r 1) (prior F t r 2) (prior F t r 3)) =
      score F (width*t+i-X (width*t+i) r *strideAt r) := by
  have he := X_read t hi' r hr
  have hl := x_below (width*t+i) r
  have hu := X_small (width*t+i) r
  rw [choose_read _ _ _ _ _ (prior_length _ _ _ _) (prior_length _ _ _ _) (prior_length _ _ _ _)
      (by omega) (by omega),he]
  split
  next eq => rw [eq]; exact prior_read _ _ hi' (by omega)
  split
  next eq => rw [eq]; exact prior_read _ _ hi' (by omega)
  · have eq : X (width*t+i) r = 3 := by omega
    rw [eq]
    exact prior_read _ _ hi' (by omega)

end Shellsort.Grid
