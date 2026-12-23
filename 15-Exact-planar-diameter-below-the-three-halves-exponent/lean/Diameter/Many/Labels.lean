module

public import Diameter.Many.Rank

@[expose] public section

/-!
# Intersecting an existing restriction and a new interval
-/

namespace Diameter.Many

open Planar.QCircuit Hub

variable {X : Type} {n L : Nat} {I : Index X n} {t : Tags}

def joined (n e q : Nat) := q*(n+1)+e

theorem joined_lt {e q b : Nat} (u : e ≤ n) (v : q < b) :
    joined n e q < b*(n+1) := by
  have p := Nat.mul_le_mul_right (n+1) v
  rw [Nat.succ_mul] at p
  unfold joined
  omega

theorem inject {e f q r : Nat} (s : e ≤ n) (t : f ≤ n) :
    joined n e q = joined n f r ↔ e = f ∧ q = r := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩;rfl⟩
  have u : ¬ q < r := by
    intro w
    have k := joined_lt s w
    rw [h,joined] at k
    omega
  have v : ¬ r < q := by
    intro w
    have k := joined_lt t w
    rw [←h,joined] at k
    omega
  have z : q = r := by omega
  unfold joined at h
  rw [z] at h
  exact ⟨by omega,z⟩

def label (I : Index X n) (L : Nat) (t : Tags) (b : X → Int) (i : Nat) (x : X) :=
  joined n (Slots.atKey I t.1 x) (bucket L b i x)

def request (I : Index X n) (L : Nat) (t : Tags) (q : X → Nat) (x : X) :=
  joined n (Slots.atKey I t.2 x) (min (q x) (2*L+1))

def narrow (I : Index X n) (L : Nat) (t : Tags) (b : X → Int) (i : Nat) (q : X → Nat) :=
  compress I (label I L t b i) (request I L t q)

def bits (n L : Nat) := depth ((2*L+2)*(n+1))

theorem narrow_spec (s : legalTags I t) {b : X → Int} (u : ∀ x, b x ≤ (L : Int))
    (i : Nat) (q : X → Nat) :
    let c := narrow I L t b i q
    legalTags I c.out ∧
    (∀ x y, accepts I c.out x y ↔ accepts I t x y ∧ bucket L b i y = q x) ∧
    c.work ≤ fee n (bits n L) := by
  have l (y : X) : bucket L b i y ≤ 2*L := by
    have := u y
    exact Nat.le_trans (Nat.div_le_self ..) (by omega)
  have a (y) : label I L t b i y < 2^bits n L :=
    Nat.lt_trans (joined_lt (s.1 y) (Nat.lt_succ_of_le (Nat.le_succ_of_le (l y)))) (depth_lt _)
  have d (x) : request I L t q x < 2^bits n L :=
    Nat.lt_trans (joined_lt (s.2 x) (Nat.lt_succ_of_le (Nat.min_le_right _ _))) (depth_lt _)
  obtain ⟨h,k,c⟩ := compress_spec I _ a d
  refine ⟨h,fun x y => (k x y).trans ?_,c⟩
  unfold label request accepts
  rw [inject (s.1 y) (s.2 x)]
  have := l y
  omega

def masked (I : Index X n) (t : Tags) (L : Nat) (Z : X → X → Int) (x y : X) :=
  if Slots.atKey I t.1 y = Slots.atKey I t.2 x then Z x y else -2*(L : Int)-1

theorem masked_ge {Z : X → X → Int} {x y : X} {v : Int} (s : -2*(L : Int) ≤ v) :
    v ≤ masked I t L Z x y ↔ accepts I t x y ∧ v ≤ Z x y := by
  unfold masked accepts
  split <;> rename_i e <;> simp only [e,true_and,false_and,iff_false] <;> omega

def Answers (I : Index X n) (t : Tags) (L : Nat) (Z : X → X → Int) (a : Array Int) :=
  ∀ x v, -2*(L : Int) ≤ v → (v ≤ Slots.atKey I a x ↔ ∃ y, accepts I t x y ∧ v ≤ Z x y)

theorem request_wins {b : X → Int} {i : Nat} {q : X → Nat} {u : Tags}
    {Z : X → X → Int} {a : Array Int}
    (p : ∀ x y, accepts I u x y ↔ accepts I t x y ∧ bucket L b i y = q x)
    (w : Answers I u L Z a) (x : X) :
    Wins L (masked I t L Z) b x i (q x) (Slots.atKey I a x) := by
  intro v h
  refine (w x v h).trans (exists_congr fun y => ?_)
  rw [p,masked_ge h]
  exact ⟨fun z => ⟨z.1.2,z.1.1,z.2⟩,fun z => ⟨⟨z.2.1,z.1⟩,z.2.2⟩⟩

end Diameter.Many
