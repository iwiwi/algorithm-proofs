module

public import RangeMode.Rectangle

@[expose] public section

namespace RangeMode.Patch
open Probe

def Interval.contains (I : Interval) (x : Nat) :=
  decide (I.start ≤ x ∧ x < I.start+I.len)

theorem active_eq (R : Rect) (i j : Nat) :
    R.active i j = (R.rows.contains i && R.cols.contains j) := by
  simp [Rect.active,Interval.contains,Bool.and_assoc]

/-- Either direction of monotonicity preserves intervals under
taking inverse images. Only order on triples is needed. -/
def Ordered (q : Nat) (L : Nat → Nat) :=
  ∀ i j k, i ≤ j → j ≤ k → k < q →
    (L i ≤ L j ∧ L j ≤ L k) ∨ (L k ≤ L j ∧ L j ≤ L i)

theorem preimage {L : Nat → Nat} {q : Nat} (h : Ordered q L) (I : Interval) :
    ∃ U : Interval, U.start+U.len ≤ q ∧
      U.len = total q (fun i => bit (I.contains (L i))) ∧
      ∀ i < q, U.contains i = I.contains (L i) := by
  induction q with
  | zero => exact ⟨⟨0,0⟩,Nat.le_refl _,rfl,fun i hi => False.elim (by omega)⟩
  | succ q ih =>
    obtain ⟨U,hU,hu,hx⟩ := ih (fun i j k a b c => h i j k a b (by omega))
    rw [total,← hu]
    cases hg : I.contains (L q) with
    | false =>
      refine ⟨U,by omega,rfl,?_⟩
      intro i hi
      by_cases he : i = q
      · rw [he,hg]; simp only [Interval.contains]; simp; omega
      exact hx i (by omega)
    | true =>
      by_cases he : U.len = 0
      · refine ⟨⟨q,1⟩,Nat.le_refl _,by rw [he]; rfl,?_⟩
        intro i hi
        by_cases e : i = q
        · rw [e,hg]; simp [Interval.contains]
        rw [← hx i (by omega)]
        have hn : ¬ (q ≤ i) := by omega
        have hv : ¬(U.start ≤ i ∧ i < U.start+U.len) := by omega
        simp only [Interval.contains,hn,false_and,hv]
      have ht : U.start+U.len = q := by
        have hs : I.contains (L U.start) = true := by
          rw [← hx U.start (by omega)]
          simp [Interval.contains]; omega
        have hm := h U.start (q-1) q (by omega) (by omega) (by omega)
        have hh : I.contains (L (q-1)) = true := by
          simp [Interval.contains] at hs hg ⊢
          omega
        rw [← hx (q-1) (by omega)] at hh
        simp [Interval.contains] at hh
        omega
      refine ⟨⟨U.start,U.len+1⟩,by simp only; omega,rfl,?_⟩
      intro i hi
      by_cases e : i = q
      · rw [e,hg]; simp [Interval.contains]; omega
      rw [← hx i (by omega)]
      have h1 : i < U.start+U.len := by omega
      have h2 : i < U.start+(U.len+1) := by omega
      simp only [Interval.contains,h1,h2]

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> rfl

theorem area_eq (R : Rect) (q : Nat) (L H : Nat → Nat) :
    square q (fun i j => bit (R.active (L i) (H j))) =
      total q (fun i => bit (R.rows.contains (L i))) *
      total q (fun j => bit (R.cols.contains (H j))) := by
  simp only [square,active_eq,bit_and,total_scale]
  rw [Nat.mul_comm]
  simp only [Nat.mul_comm (bit _) (total _ _),total_scale]

theorem dispersion_real {L H : Nat → Nat} {q : Nat} (hl : Ordered q L) (hh : Ordered q H)
    (R : Rect) (p : Nat) (code : Nat → Nat) :
    2^p * square q (fun i j => bit (R.active (L i) (H j) && decide (value p i j = code R.label))) ≤
    4*2^p + 4*square q (fun i j => bit (R.active (L i) (H j))) := by
  obtain ⟨X,_,hx,hs⟩ := preimage hl R.rows
  obtain ⟨Y,_,hy,ht⟩ := preimage hh R.cols
  let B := Rect.mk X Y (code R.label)
  have ha : B.area = square q (fun i j => bit (R.active (L i) (H j))) := by
    rw [area_eq,← hx,← hy]; rfl
  rw [← ha]
  apply Nat.le_trans _ (dispersion q p B)
  apply Nat.mul_le_mul_left; apply square_le
  intro i hi j hj
  simp only [Rect.useful,B,active_eq,hs i hi,ht j hj]
  exact Nat.le_refl _

def load (rs : List Rect) (l r : Nat) :=
  (rs.map fun R => bit (R.active l r)).sum

def contributions (rs : List Rect) (code : Nat → Nat) (l r v : Nat) :=
  (rs.map fun R => bit (R.active l r && decide (v = code R.label))).sum

theorem many_real {L H : Nat → Nat} {q : Nat} (hl : Ordered q L) (hh : Ordered q H)
    (rs : List Rect) (p : Nat) (code : Nat → Nat) :
    2^p * square q (fun i j => contributions rs code (L i) (H j) (value p i j)) ≤
    4*2^p*rs.length + 4*square q (fun i j => load rs (L i) (H j)) := by
  induction rs with
  | nil => simp [load,contributions,square_const]
  | cons R rs ih =>
    have he := dispersion_real hl hh R p code
    unfold load contributions at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,square_add,Nat.mul_add,Nat.mul_one]
    omega

end RangeMode.Patch
