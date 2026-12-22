module

public import RangeMode.Digits

@[expose] public section

/-! The shared multiplication rule of Karingula and Lovett, Lemma 2.3
(arXiv:2610.15663), with a fourth column digit reserved for padding.
The row digit consists of (h,u), the column digit of v. The shared
labels are (ins u i, ins v j); the code uses no query-dependent
linear forms other than the private product for a fixed digit pair. -/
namespace RangeMode.Rule
open Digits

theorem replace_term {k h : Nat} {f g : VectorI} (hh : h < k)
    (he : ∀ l < k, l ≠ h → f l = g l) :
    sumI k f = sumI k g + f h - g h := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sumI, sumI]
    by_cases hk : k = h
    · subst k
      have heq : sumI h f = sumI h g := sumI_congr fun i hi => he i (by omega) (by omega)
      omega
    · have hu := ih (by omega) (fun i hi => he i (by omega))
      have hx := he k (by omega) hk
      omega

def rowSize (m : Nat) := (m+1) * 2^m
def colSize (m : Nat) := 4^m
def common (m : Nat) := 2^(m+1) * 4^(m+1)
def privateCount (m : Nat) := rowSize m * colSize m

def extendU (u : VectorI) (d : Nat) : Int := if d < 2 then u d else 0
def extendV (v : VectorI) (d : Nat) : Int := if d < 2 then v d else -(v 0 + v 1)

def signed (i : Nat) (x : Int) := if i = 0 then x else -x
def masked (i : Nat) (x : Int) := if i = 0 then x else 0

def leftAtom (m : Nat) (U : Matrix) (a b l : Nat) : Int :=
  signed (get 2 l a) (extendU (U (pair (2^m) l (del 2 l a))) (get 4 l b))

def rightAtom (V : Matrix) (a b l : Nat) : Int :=
  masked (get 2 l a) (extendV (V (del 4 l b)) (get 4 l b))

def leftForm (m : Nat) (U : Matrix) (a b : Nat) :=
  sumI (m+1) (leftAtom m U a b)

def rightForm (m : Nat) (V : Matrix) (a b : Nat) :=
  sumI (m+1) (rightAtom V a b)

def lineL (m : Nat) (U : Matrix) (h u v i j : Nat) :=
  leftForm m U (ins 2 h u i) (ins 4 h v j)

def lineR (m : Nat) (V : Matrix) (h u v i j : Nat) :=
  rightForm m V (ins 2 h u i) (ins 4 h v j)

def privateL (m : Nat) (U : Matrix) (h u v : Nat) :=
  lineL m U h u v 0 2 + lineL m U h u v 1 2

def privateR (m : Nat) (V : Matrix) (h u v : Nat) :=
  lineR m V h u v 1 0 + lineR m V h u v 1 1 + lineR m V h u v 1 2

theorem expand_left {m h i j : Nat} (hh : h ≤ m) (hi : i < 2) (hj : j < 4)
    (U : Matrix) (u v : Nat) :
    lineL m U h u v i j = lineL m U h u v i 2 +
      signed i (extendU (U (pair (2^m) h u)) j) := by
  unfold lineL leftForm
  have ht := replace_term (k := m+1) (h := h)
    (f := leftAtom m U (ins 2 h u i) (ins 4 h v j))
    (g := leftAtom m U (ins 2 h u i) (ins 4 h v 2)) (Nat.succ_le_succ hh) (by
      intro l _ hl
      rw [leftAtom, leftAtom, get_other hj (by decide : 2 < 4) hl])
  rw [ht]
  simp only [leftAtom, get_ins hi, del_ins hi, get_ins hj, get_ins (by decide : 2 < 4)]
  simp [extendU, signed]

theorem expand_right {m h i j : Nat} (hh : h ≤ m) (hi : i < 2) (hj : j < 4)
    (V : Matrix) (u v : Nat) :
    lineR m V h u v i j = lineR m V h u v 1 j +
      masked i (extendV (V v) j) := by
  unfold lineR rightForm
  have ht := replace_term (k := m+1) (h := h)
    (f := rightAtom V (ins 2 h u i) (ins 4 h v j))
    (g := rightAtom V (ins 2 h u 1) (ins 4 h v j)) (Nat.succ_le_succ hh) (by
      intro l _ hl
      rw [rightAtom, rightAtom, get_other hi (by decide : 1 < 2) hl])
  rw [ht]
  simp only [rightAtom, get_ins hi, del_ins hj, get_ins hj, get_ins (by decide : 1 < 2)]
  simp [masked]

def six (v : Nat → Nat → Int) : Int :=
  v 0 0 + v 0 1 + v 0 2 + v 1 0 + v 1 1 + v 1 2

theorem cancellation (x y u v : VectorI) :
    six (fun i j => (x i + signed i (extendU u j)) * (y j + masked i (extendV v j)))
      - (x 0 + x 1) * (y 0 + y 1 + y 2) =
      u 0 * v 0 + u 1 * v 1 := by
  simp [six, signed, masked, extendU, extendV]
  grind

theorem six_congr {f g : Nat → Nat → Int} (he : ∀ i < 2, ∀ j < 3, f i j = g i j) :
    six f = six g := by
  unfold six
  rw [he 0 (by decide) 0 (by decide), he 0 (by decide) 1 (by decide),
      he 0 (by decide) 2 (by decide), he 1 (by decide) 0 (by decide),
      he 1 (by decide) 1 (by decide), he 1 (by decide) 2 (by decide)]

theorem rule {m h : Nat} (hh : h ≤ m) (U V : Matrix) (u v : Nat) :
    six (fun i j => lineL m U h u v i j * lineR m V h u v i j) -
      privateL m U h u v * privateR m V h u v =
      U (pair (2^m) h u) 0 * V v 0 + U (pair (2^m) h u) 1 * V v 1 := by
  let x := fun i => lineL m U h u v i 2
  let y := fun j => lineR m V h u v 1 j
  rw [← cancellation x y (U (pair (2^m) h u)) (V v)]
  unfold privateL privateR
  apply congrArg (fun z => z - (x 0 + x 1) * (y 0 + y 1 + y 2))
  apply six_congr
  intro i hi j hj
  rw [expand_left hh hi (by omega : j < 4) U u v, expand_right hh hi (by omega : j < 4) V u v]

end RangeMode.Rule
