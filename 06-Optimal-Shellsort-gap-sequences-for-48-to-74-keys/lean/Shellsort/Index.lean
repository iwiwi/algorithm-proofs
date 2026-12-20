module

public import Shellsort.Checks

/-! Moving from counts of starts and targets to the index of a state. -/

@[expose] public section
namespace Shellsort.Grid
open Rank

def starts (r : Nat) := if r < 8 then 3 else 2
def pairs (r : Nat) := if r < 4 then 3 else 2

def Admissible (x y : Counts) :=
  ∀ r < 9, y r ≤ x r ∧ x r ≤ starts r ∧ y r ≤ pairs r

def label (a b : Nat) := a*(a+1)/2+b

def number (d : Counts) :=
  d 0 + 10*d 1 + 100*d 2 + 1000*d 3 + 10000*d 4 + 90000*d 5 +
  810000*d 6 + 7290000*d 7 + 65610000*d 8

def encode (x y : Counts) := number (fun r => label (x r) (y r))

theorem label_ok {x y : Counts} (ha : Admissible x y) {r : Nat} (hr : r < 9) :
    label (x r) (y r) < radix r ∧ fstDigit (label (x r) (y r)) = x r ∧
    sndDigit (label (x r) (y r)) = y r := by
  have ht : ∀ i : Fin 9, ∀ a b : Fin 4,
      b.val ≤ a.val → a.val ≤ starts i → b.val ≤ pairs i →
      label a b < radix i ∧ fstDigit (label a b) = a.val ∧ sndDigit (label a b) = b.val :=
    by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ha r hr
  have hx : x r < 4 := by unfold starts at h2; split at h2 <;> omega
  exact ht ⟨r,hr⟩ ⟨_,hx⟩ ⟨y r,by omega⟩ h1 h2 h3

theorem number_ok (d : Counts) (hd : ∀ r < 9, d r < radix r) :
    number d < size ∧ ∀ r < 9, digit (number d) r = d r := by
  have h0 : d 0 < 10 := hd 0 (by decide)
  have h1 : d 1 < 10 := hd 1 (by decide)
  have h2 : d 2 < 10 := hd 2 (by decide)
  have h3 : d 3 < 10 := hd 3 (by decide)
  have h4 : d 4 < 9 := hd 4 (by decide)
  have h5 : d 5 < 9 := hd 5 (by decide)
  have h6 : d 6 < 9 := hd 6 (by decide)
  have h7 : d 7 < 9 := hd 7 (by decide)
  have h8 : d 8 < 6 := hd 8 (by decide)
  constructor
  · unfold number size
    omega
  intro r hr
  have eq : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [digit,period,strideAt,radix,number,width] <;> omega

theorem encode_ok {x y : Counts} (ha : Admissible x y) :
    encode x y < size ∧ ∀ r < 9, X (encode x y) r = x r ∧ Y (encode x y) r = y r := by
  have ht := number_ok (fun r => label (x r) (y r)) (fun _ hr => (label_ok ha hr).1)
  refine ⟨ht.1,?_⟩
  intro r hr
  unfold X Y encode
  rw [ht.2 _ hr]
  exact (label_ok ha hr).2

def Increment (u v : Counts) (r : Nat) := ∀ i < 9, v i = u i + if i = r then 1 else 0

theorem number_add {d e : Counts} {r a : Nat} (hr : r < 9)
    (h : ∀ i < 9, e i = d i + if i = r then a else 0) :
    number e = number d + a * strideAt r := by
  unfold number
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
      h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]
  have eq : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [strideAt] <;> omega

theorem label_succ (a b : Nat) : label (a+1) b = label a b + (a+1) := by
  unfold label
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add a (a+1) 1, Nat.mul_one]
  omega

theorem encode_start {x y u : Counts} {r : Nat} (hr : r < 9) (h : Increment x u r) :
    encode u y = encode x y + u r * strideAt r := by
  apply number_add hr
  intro j hj
  rw [h j hj]
  by_cases he : j = r
  · subst j
    rw [h r hr]
    simp [label_succ]
  · simp [he]

theorem encode_target {x y v : Counts} {r : Nat} (hr : r < 9) (h : Increment y v r) :
    encode x v = encode x y + 1 * strideAt r := by
  apply number_add hr
  intro j hj
  rw [h j hj]
  simp [label,Nat.add_assoc]

end Shellsort.Grid
