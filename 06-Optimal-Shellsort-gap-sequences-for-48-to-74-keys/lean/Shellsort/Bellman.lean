module

public import Shellsort.Pages

/-!
# A certificate of upper bounds

On entering a state with the forbidden pattern, discard the low bit of
the incoming score. The other bits are twice the numerical upper bound.
Both conditions below are lower bounds on the available credit at the
destination of an edge.
-/

@[expose] public section
namespace Shellsort.Grid

open Planes Price Rank

/-- Dropping the parity bit only when the forbidden pattern is present. -/
def adjusted (s b : Nat) : Nat :=
  if X s 0 = 0 ∧ 0 < Y s 3 ∧ 2 ≤ V s 2 then b - b%2 else b

def startLaw (F : Book) (s r : Nat) : Prop :=
  Y s r < X s r →
    adjusted s (score F (s-X s r*strideAt r)) + 2*later (V s) r ≤
      score F s + 2*localLoss r (Y s r)

def targetLaw (F : Book) (s r : Nat) : Prop :=
  let u := (r+8)%9
  0 < Y s r →
    adjusted s (score F (s-1*strideAt r)) + 2*later (V s) u ≤
      score F s + 2*(X s u - 1)

def ValidAt (F : Book) (s : Nat) : Prop :=
  ∀ r < 9, startLaw F s r ∧ targetLaw F s r

def PageOk (F : Book) (t : Nat) : Prop :=
  ∀ i < width, ValidAt F (width*t+i)

def truncate (z : Nat) : Word → Word
  | [] => []
  | x :: xs => cut x z :: xs

def insufficient (z : Nat) (prev now p l : Word) :=
  above (addWord (truncate z prev) (0::p)) (addWord now (0::l))

def mistakes (F : Book) (t z : Nat) (a b p : Cells) (r : Nat) : Nat :=
  let u := (r+8)%9
  let now := page F t
  let x := a r
  let y := b r
  let one := prior F t r 1
  let fromX := choose x one (prior F t r 2) (prior F t r 3)
  (above x y &&& insufficient z fromX now (p r) (startPenalty r y)) |||
  (orAll y &&& insufficient z one now (p u) (targetPenalty (a u)))

def alarms (F : Book) (t : Nat) : Nat :=
  let a := fields t fstDigit
  let b := fields t sndDigit
  let c := totals a b
  let p := prices unitMask c
  orAll ((List.range 9).map (mistakes F t (barrier a b c) a b p)) &&& unitMask

theorem truncate_read {i z s : Nat} (w : Word)
    (hz : bit i z = true ↔ forbidden s) :
    val i (truncate z w) = adjusted s (val i w) := by
  unfold forbidden at hz
  unfold adjusted
  cases w with
  | nil => simp [truncate,val]
  | cons a xs =>
    rw [truncate,val,val,bit_cut]
    simp only [←hz]
    cases bit i a <;> cases bit i z <;> simp <;> omega

theorem enough {i z s : Nat} (hz : bit i z = true ↔ forbidden s)
    {prev now p l : Word} (hn : bit i (insufficient z prev now p l) = false) :
    adjusted s (val i prev) + 2 * val i p ≤ val i now + 2 * val i l := by
  rw [insufficient,above_false, val_addWord, val_addWord,truncate_read _ hz] at hn
  simpa only [val,bit_zero,Bool.toNat_false,Nat.zero_add] using hn

theorem no_mistake (i t : Nat) (hi' : i < width) (F : Book) (r : Nat) (hr : r < 9)
    (h : bit i (alarms F t) = false) :
    startLaw F (width*t+i) r ∧ targetLaw F (width*t+i) r := by
  let a := fields t fstDigit
  let b := fields t sndDigit
  let c := totals a b
  let z := barrier a b c
  let p := prices unitMask c
  let u := (r+8)%9
  let s := width*t+i
  have hd : bit i unitMask = true := bit_mask hi'
  have hz : bit i z = true ↔ forbidden s := barrier_true _ hi'
  have ha : Represents i 9 a (X s) := X_read t hi'
  have hb : Represents i 9 b (Y s) := Y_read t hi'
  have hp : Represents i 9 p (later (V s)) :=
    prices_correct hd (V_read _ hi') (fits_V _)
  have hu : u < 9 := Nat.mod_lt _ (by decide)
  have he : bit i (mistakes F t z a b p r) = false := by
    change bit i (orAll ((List.range 9).map (mistakes F t z a b p)) &&& unitMask) = false at h
    rw [bit_and,hd,Bool.and_true,←Bool.not_eq_true,any_true] at h
    rw [←Bool.not_eq_true]
    exact fun ht => h ⟨_,List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩,ht⟩
  change bit i ((above (a r) (b r) &&&
    insufficient z (choose (a r) (prior F t r 1) (prior F t r 2) (prior F t r 3))
      (page F t) (p r) (startPenalty r (b r))) |||
    (orAll (b r) &&& insufficient z (prior F t r 1)
      (page F t) (p u) (targetPenalty (a u)))) = false at he
  rw [bit_or, Bool.or_eq_false_iff, bit_and,bit_and] at he
  constructor
  · intro hx
    have ht : bit i (above (a r) (b r)) = true := by
      rw [above_true,ha _ hr,hb _ hr]
      exact hx
    rw [ht,Bool.true_and] at he
    have hh := enough hz he.1
    have hf : val i (b r) < 4 := by rw [hb _ hr]; exact Y_small _ _
    rw [hp _ hr,screen hi',startPenalty_read _ _ _ hf,hb _ hr] at hh
    rw [fromStart F t hi' hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)] at hh
    exact hh
  · intro hy
    have ht : bit i (orAll (b r)) = true := by
      rw [any_val,hb _ hr]
      exact hy
    rw [ht,Bool.true_and] at he
    have hh := enough hz he.2
    have hf : val i (a u) < 4 := by rw [ha _ hu]; exact X_small _ _
    rw [hp _ hu,screen hi',targetPenalty_read _ _ hf,ha _ hu,
      prior_read F t hi' (Nat.le_trans hy (y_below _ _))] at hh
    exact hh

theorem page_ok (F : Book) (t : Nat) (ha : alarms F t = 0) : PageOk F t := by
  intro i hi' r hr
  exact no_mistake i t hi' F r hr (by rw [ha,bit_zero])

theorem all_ok (F : Book) (h : ∀ t < tiles, PageOk F t) :
    ∀ s < size, ValidAt F s := by
  intro s hs
  have hb : s / width < tiles := by
    unfold width tiles
    unfold size at hs
    omega
  have := h _ hb (s%width) (Nat.mod_lt _ (by decide))
  rw [Nat.add_comm,Nat.mod_add_div] at this
  exact this

end Shellsort.Grid
