module

public import RangeMode.Pullback

@[expose] public section

namespace RangeMode.Patch
open Probe

theorem fixed_row {q f p : Nat} (hq : q = f*2^p) (i z : Nat) :
    total q (fun j => bit (decide (value p i j = z))) ≤ f := by
  apply Mix.injective_count (key := fun j => j/2^p)
  · intro j hj
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← hq]; exact hj
  · intro j _ b _ h₁ h₂ he
    have h₁ := of_decide_eq_true h₁
    have h₂ := of_decide_eq_true h₂
    unfold value at h₁ h₂
    exact rev_distinct he (by omega)

theorem fixed_col {q f p : Nat} (hq : q = f*2^p) (j z : Nat) :
    total q (fun i => bit (decide (value p i j = z))) ≤ f := by
  apply Mix.injective_count (key := fun i => i/2^p)
  · intro i hi
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← hq]; exact hi
  · intro i _ a _ h₁ h₂ he
    have h₁ := of_decide_eq_true h₁
    have h₂ := of_decide_eq_true h₂
    unfold value at h₁ h₂
    have hm : i%2^p = a%2^p := by omega
    have hi := Nat.div_add_mod i (2^p)
    rw [he,hm,Nat.div_add_mod] at hi
    exact hi.symm

def multiplicity (xs : List Nat) (code : Nat → Nat) (v : Nat) :=
  (xs.map fun x => bit (decide (v = code x))).sum

theorem single_menu {q f : Nat} {V : Nat → Nat} (code : Nat → Nat)
    (hb : ∀ z, total q (fun j => bit (decide (V j = z))) ≤ f)
    (xs : List Nat) : total q (fun j => multiplicity xs code (V j)) ≤ f*xs.length := by
  induction xs with
  | nil => simp [multiplicity,total_const]
  | cons x xs ih =>
    have hx := hb (code x)
    unfold multiplicity at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,total_add,Nat.mul_succ]
    omega

theorem in_menu {xs : List Nat} {z : Nat} (hz : z ∈ xs) (code : Nat → Nat) :
    1 ≤ multiplicity xs code (code z) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change 1 ≤ bit (decide (code z = code x)) + multiplicity xs code (code z)
    rcases List.mem_cons.mp hz with h|h
    · rw [h]; simp [bit]
    · have := ih h; omega

theorem in_patch {rs : List Rect} {l r z : Nat}
    (hz : ∃ R ∈ rs, R.active l r = true ∧ z = R.label) (code : Nat → Nat) :
    1 ≤ contributions rs code l r (code z) := by
  induction rs with
  | nil => simp at hz
  | cons B rs ih =>
    change 1 ≤ bit (B.active l r && decide (code z = code B.label)) + contributions rs code l r (code z)
    obtain ⟨R,hr,ha,he⟩ := hz
    rcases List.mem_cons.mp hr with h|h
    · subst R; simp [ha,he,bit]
    · have := ih ⟨R,h,ha,he⟩; omega

structure Advice where
  left : Nat → List Nat
  right : Nat → List Nat
  patches : List Rect

namespace Advice

def Eligible (A : Advice) (l r x : Nat) :=
  x ∈ A.left l ∨ x ∈ A.right r ∨
    ∃ R ∈ A.patches, R.active l r = true ∧ x = R.label

def hits (A : Advice) (code : Nat → Nat) (l r v : Nat) :=
  multiplicity (A.left l) code v + multiplicity (A.right r) code v +
  contributions A.patches code l r v

theorem eligible_hit {A : Advice} {l r z : Nat}
    (code : Nat → Nat) (h : A.Eligible l r z) : 1 ≤ A.hits code l r (code z) := by
  unfold hits
  rcases h with h|h|h
  · have := in_menu h code; omega
  · have := in_menu h code; omega
  · have := in_patch h code; omega

theorem coverage {L H : Nat → Nat} {q f p : Nat} (hl : Ordered q L) (hh : Ordered q H)
    (hq : q = f*2^p) (A : Advice) (code : Nat → Nat) :
    2^p * square q (fun i j => A.hits code (L i) (H j) (value p i j)) ≤
    q*(total q (fun i => (A.left (L i)).length) + total q (fun j => (A.right (H j)).length)) +
    (4*2^p * A.patches.length + 4*square q (fun i j => load A.patches (L i) (H j))) := by
  have h1 := total_le (n := q) fun i _ => single_menu code (fixed_row hq i) (A.left (L i))
  have h2 := total_le (n := q) fun j _ => single_menu code (fixed_col hq j) (A.right (H j))
  rw [total_scale] at h1 h2
  unfold hits
  rw [square_add,square_add,Nat.mul_add]
  apply Nat.add_le_add _ (many_real hl hh A.patches p code)
  rw [total_flip q q] at h2
  have ht := Nat.mul_le_mul_left (2^p) (Nat.add_le_add h1 h2)
  rw [← Nat.mul_add f,← Nat.mul_assoc,Nat.mul_comm (2^p) f,← hq] at ht
  exact ht

end Advice
end RangeMode.Patch
