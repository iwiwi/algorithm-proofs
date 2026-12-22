module

public import RangeMode.BulkBounds

@[expose] public section

/-! One Boolean witness, with one product per group.
All products use virtual restrictions of the same predicates. -/
namespace RangeMode.Witness
open Bulk Thin Digits

abbrev Test := Nat → Work Bool

def scan (f : Test) : Nat → Work (Option Nat)
  | 0 => ⟨none,4⟩
  | n+1 =>
    let t := f n
    if t.val then ⟨some n,16+t.time⟩
    else Work.charge (16+t.time) (scan f n)

def Found (n : Nat) (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ i < n, ¬P i
  | some i => i < n ∧ P i

theorem scan_spec {n : Nat} {f : Test} {P : Nat → Prop}
    (h : ∀ i < n, (f i).val = true ↔ P i) : Found n P (scan f n).val := by
  induction n with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have ht := h n (by omega)
    have he := ih (fun i hi => h i (by omega))
    rw [scan]
    dsimp only
    split
    · exact ⟨by omega,ht.mp (by assumption)⟩
    · rename_i hn
      dsimp only [Work.charge]
      cases e : (scan f n).val with
      | none =>
        rw [e,Found] at he
        intro i hi
        by_cases h' : i = n
        · subst i; exact fun hp => hn (ht.mpr hp)
        · exact he i (by omega)
      | some i =>
        rw [e,Found] at he
        exact ⟨by omega,he.2⟩

theorem scan_time {f : Test} {t : Nat} (ht : ∀ i, (f i).time ≤ t) (n : Nat) :
    (scan f n).time ≤ 4+n*(16+t) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have := ht n
    rw [scan,Nat.succ_mul]
    dsimp only
    split <;> simp only [Work.charge] <;> omega

abbrev Gate := Nat → Nat → Bool

def X (W g : Nat) (x : Gate) : Matrix :=
  fun i k => if k / W = g ∧ x i k then 1 else 0

def Y (y : Gate) : Matrix := fun j k => if y j k then 1 else 0

def Match (x y : Gate) (i j k : Nat) := x i k = true ∧ y j k = true

theorem positive {Q W G g : Nat} (e : G*W = Q) (hg : g < G) (x y : Gate) (i j : Nat) :
    0 < entry Q (X W g x) (Y y) i j ↔
      ∃ h < W, Match x y i j (pair W g h) := by
  let f := fun k => X W g x i k * Y y j k
  have hn : ∀ k < Q, 0 ≤ f k := by
    intro k _; dsimp [f,X,Y]; split <;> split <;> decide
  rw [show entry Q _ _ _ _ = sumI Q f from rfl,(sumI_positive hn).2]
  constructor
  · rintro ⟨k,hk,hf⟩
    have hp : 0 < W := Nat.pos_of_mul_pos_left (e ▸ Nat.zero_lt_of_lt hk : 0 < G*W)
    dsimp only [f,X,Y] at hf
    split at hf
    · rename_i hc
      split at hf
      · rename_i hy
        exact ⟨k%W,Nat.mod_lt k hp,by rw [← hc.1,Rule.pair_eta]; exact ⟨hc.2,hy⟩⟩
      · simp at hf
    · simp at hf
  · rintro ⟨h,hh,hx,hy⟩
    exact ⟨_,e ▸ pair_lt hg hh,by simp [f,X,Y,pair_fst hh,hx,hy]⟩

structure Index where
  P : Product
  G : Nat
  W : Nat
  dim : G*W = P.d
  rows : P.n = P.d
  cols : P.w = P.d

namespace Index

def space (I : Index) := I.G*I.P.body

def build (I : Index) (x y : Gate) :=
  pack I.P.body (fun g => I.P.build (X I.W g x) (Y y))

def test (I : Index) (a : Nat) (x y : Gate) (mem : Mem) (i j : Nat) : Test :=
  fun g =>
    let v := I.P.query a (X I.W g x) (Y y) (view mem (g*I.P.body)) i j
    ⟨decide (0 < v.val),v.time+12⟩

def check (W a : Nat) (x y : Gate) (i j g : Nat) : Test := fun h =>
  ⟨x i (pair W g h) && y j (pair W g h), 2*a+16⟩

def lookup (I : Index) (a : Nat) (x y : Gate) (mem : Mem) (i j : Nat) :
    Work (Option Nat) :=
  let t := scan (I.test a x y mem i j) I.G
  match t.val with
  | none => ⟨none,t.time+16⟩
  | some g =>
    let w := scan (check I.W a x y i j g) I.W
    ⟨w.val.map (pair I.W g), t.time+32+w.time⟩

theorem test_spec {I : Index} {x y : Gate} {mem : Mem} {i j : Nat}
    (hm : Agrees I.space mem (I.build x y)) (hi : i < I.P.d) (hj : j < I.P.d)
    (a g : Nat) (hg : g < I.G) :
    (I.test a x y mem i j g).val = true ↔ ∃ h < I.W, Match x y i j (pair I.W g h) := by
  have he := (Product.preserves (P := I.P) (X := X I.W g x) (Y := Y y)
    (pack_at hm hg) (i := i) (j := j) (by rwa [I.rows]) (by rwa [I.cols]) a).1
  simp only [test,decide_eq_true_eq,he,positive I.dim hg]

theorem lookup_spec {I : Index} {x y : Gate} {mem : Mem} {i j : Nat}
    (hm : Agrees I.space mem (I.build x y)) (hi : i < I.P.d) (hj : j < I.P.d) (a : Nat) :
    Found I.P.d (Match x y i j) (I.lookup a x y mem i j).val := by
  have ht := scan_spec (test_spec hm hi hj a)
  unfold lookup
  dsimp only
  cases e : (scan (I.test a x y mem i j) I.G).val with
  | none =>
    rw [e,Found] at ht
    intro k hk h
    rw [← I.dim] at hk
    have hp : 0 < I.W := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk)
    exact ht (k/I.W) ((Nat.div_lt_iff_lt_mul hp).mpr hk)
      ⟨k%I.W,Nat.mod_lt _ hp,by rw [Rule.pair_eta]; exact h⟩
  | some g =>
    rw [e,Found] at ht
    have hc := scan_spec (f := check I.W a x y i j g) (n := I.W)
      (P := fun h => Match x y i j (pair I.W g h)) (by simp [check,Match])
    dsimp only
    cases e' : (scan (check I.W a x y i j g) I.W).val with
    | none =>
      rw [e',Found] at hc
      obtain ⟨h,hh,he⟩ := ht.2
      exact False.elim (hc h hh he)
    | some h =>
      rw [e',Found] at hc
      exact ⟨by rw [← I.dim]; exact pair_lt ht.1 hc.1,hc.2⟩

def time (I : Index) (a : Nat) :=
  40 + I.G*(16+(I.P.time a+12)) + I.W*(16+(2*a+16))

theorem lookup_time (I : Index) (a : Nat) (x y : Gate) (mem : Mem) (i j : Nat) :
    (I.lookup a x y mem i j).time ≤ I.time a := by
  have ht : ∀ g, (I.test a x y mem i j g).time ≤ I.P.time a+12 := by
    intro g
    exact Nat.add_le_add_right
      (Nat.le_trans (Nat.le_add_right _ _) (I.P.query_time _ _ _ _ _ _)) _
  have hu := scan_time ht I.G
  unfold lookup time
  dsimp only
  split
  · dsimp only; omega
  · rename_i g _
    have hw := scan_time (f := check I.W a x y i j g) (t := 2*a+16) (fun _ => Nat.le_refl _) I.W
    dsimp only; omega

end Index
end RangeMode.Witness
