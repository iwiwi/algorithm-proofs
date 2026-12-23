module

public import Diameter.Timeline
public import Diameter.CompressTrees

@[expose] public section

/-!
# Charging the interval tree

A boundary is billed once per level. A node passes at most eight
clusters per moving record plus two more. The charging argument
also covers scans of discarded and empty lists.
-/

namespace Diameter.Cluster
open TimeLine

variable {A : Type} {h l m r a b : Nat} {jobs : List (Span A)}

def units (h l r a : Nat) (jobs : List (Span A)) :=
  a + jobs.length + (12*(r-l)-6) + h*(18*TimeLine.changes l r jobs)

theorem alone (lt : l < r) (jobs : List (Span A)) (h a : Nat) :
    a+jobs.length+1 ≤ units h l r a jobs := by unfold units; omega

theorem children (lm : l < m) (mr : m < r) (count : b ≤ 8*TimeLine.changes l r jobs+2) :
    a+jobs.length+1+units h l m b (moving l r jobs)+units h m r b (moving l r jobs) ≤
    units (h+1) l r a jobs := by
  have := moving_length l r jobs
  have split := changes_split (Nat.le_of_lt lm) (Nat.le_of_lt mr) jobs
  have big := Nat.mul_le_mul_left h (Nat.mul_le_mul_left 18 split)
  rw [Nat.mul_add 18,Nat.mul_add h] at big
  unfold units
  rw [Nat.succ_mul h]
  omega

variable {V D F : Type} {P : Ports D} {o : Nat → D} {k n : Nat} {xs : List (Row D F)}
    {spans : List (Span (Row D F))}

def Across (P : Ports D) (o : Nat → D) (n l r : Nat) (xs : List (Row D F))
    (jobs : List (Span (Row D F))) :=
  ∀ i, l ≤ i → i < r → Valid P (o i) (xs++now i jobs) ∧ (xs++now i jobs).length < 2^n

def base (l r : Nat) (xs : List A) (jobs : List (Span A)) := xs++stable l r jobs

theorem move_perm (lo : l ≤ a) (hi : a < r) (xs : List A) (jobs : List (Span A)) :
    (xs++now a jobs).Perm (base l r xs jobs ++ now a (moving l r jobs)) := by
  rw [base,List.append_assoc]
  exact (decomposition lo hi jobs).append_left xs

theorem Across.expose (ok : Across P o n l r xs spans) (lo : l ≤ a) (hi : a < r) :
    Valid P (o a) (base l r xs spans ++ now a (moving l r spans)) ∧
    (base l r xs spans ++ now a (moving l r spans)).length < 2^n := by
  have p := move_perm lo hi xs spans
  obtain ⟨v,s⟩ := ok a lo hi
  exact ⟨v.perm p,p.length_eq ▸ s⟩

variable [DecidableEq D]

def overhead (k n : Nat) := labor k n + 8

def prep (P : Ports D) (n l r : Nat) (xs : List (Row D F)) (spans : List (Span (Row D F))) :=
  (compress P n (base l r xs spans)).add (5*spans.length+xs.length+1)

theorem prep_spec (p : Proper P k) (lt : l < r) (ok : Across P o n l r xs spans) :
    Steps P (16*n) (base l r xs spans) (prep P n l r xs spans).out ∧
    (prep P n l r xs spans).out.length ≤ 8*TimeLine.changes l r spans+2 ∧
    (prep P n l r xs spans).work+1 ≤ (xs.length+spans.length+1)*overhead k n := by
  obtain ⟨v,s⟩ := ok.expose (Nat.le_refl _) lt
  rw [List.length_append] at s
  obtain ⟨e,a,_⟩ := compress_spec p v n (by omega)
  have small : (base l r xs spans).length < 2^n := by omega
  have cost := compress_time p v small
  have := now_length l (moving l r spans)
  have := moving_length l r spans
  refine ⟨e,by rw [prep,Meter.add_out]; omega,?_⟩
  have len : (base l r xs spans).length+1 ≤ xs.length+spans.length+1 := by
    have := stable_length l r spans
    rw [base,List.length_append]
    omega
  have := Nat.mul_le_mul_right (labor k n) len
  rw [prep,Meter.add_work,overhead,Nat.mul_add _ (labor k n)]
  omega

theorem Across.descend (p : Proper P k) (ok : Across P o n l r xs spans)
    (lt : l < r) (la : l ≤ a) (br : b ≤ r) :
    Across P o n a b (prep P n l r xs spans).out (moving l r spans) := by
  have pass := (prep_spec p lt ok).1
  intro i ai ib
  obtain ⟨v,s⟩ := ok.expose (a:=i) (by omega) (by omega)
  have := pass.monotone
  rw [List.length_append] at s
  exact ⟨pass.valid p v,by rw [List.length_append]; omega⟩

end Diameter.Cluster
