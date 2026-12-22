module
public import Planar.QBoxes

@[expose] public section

/-! Half-open bisection, recording the exact sequence of probes.
    Only queries inside the supplied interval need be meaningful. -/
namespace Planar.QBisect

abbrev Test := Nat → Bool

def go (p : Test) : Nat → Nat → Nat → Nat × List Nat
  | 0,a,_ => (a,[])
  | k+1,a,b =>
    if a < b then
      let t := (a+b)/2
      let y := if p t then go p k a t else go p k (t+1) b
      (y.1,t::y.2)
    else (a,[])

def Up (p : Test) (a b : Nat) :=
  ∀ i j, a ≤ i → i < j → j < b → p i = true → p j = true

structure Split (p : Test) (a b k : Nat) (z : Nat × List Nat) : Prop where
  low : a ≤ z.1
  high : z.1 ≤ b
  cut : ∀ t, a ≤ t → t < b → (p t = true ↔ z.1 ≤ t)
  probes : ∀ t ∈ z.2, a ≤ t ∧ t < b
  len : z.2.length ≤ k

variable {p : Test} {a b k t : Nat}

theorem complete (le : a ≤ b) (size : b-a < 2^k) (mono : Up p a b) :
    Split p a b k (go p k a b) := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at size
    simp only [go]
    exact ⟨Nat.le_refl _,le,fun _ _ _ => by omega,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.pow_succ] at size
    rw [go]
    by_cases pos : a < b
    · rw [ite_eq_left pos]
      let t := (a+b)/2
      have lo : a ≤ t := by unfold t;omega
      have hi : t < b := by unfold t;omega
      dsimp only
      by_cases test : p t = true
      · rw [ite_eq_left test]
        have z := ih (a:=a) (b:=t) lo (by unfold t;omega)
          (fun i j h e f => mono i j h e (by omega))
        refine ⟨z.low,Nat.le_trans z.high (Nat.le_of_lt hi),?_,?_,Nat.succ_le_succ z.len⟩
        · intro i h l
          rcases Nat.lt_trichotomy i t with u|rfl|u
          · exact z.cut _ h u
          · exact iff_of_true test z.high
          · exact iff_of_true (mono _ _ lo u l test) (Nat.le_trans z.high (Nat.le_of_lt u))
        · intro i m
          rcases List.mem_cons.mp m with rfl|x
          · exact ⟨lo,hi⟩
          · have := z.probes _ x;omega
      · rw [ite_eq_right test]
        have z := ih (a:=t+1) (b:=b) hi (by unfold t;omega)
          (fun i j h e f => mono i j (by omega) e f)
        refine ⟨Nat.le_trans (by omega : a ≤ t+1) z.low,z.high,?_,?_,Nat.succ_le_succ z.len⟩
        · intro i h l
          rcases Nat.lt_trichotomy i t with u|rfl|u
          · exact iff_of_false (fun w => test (mono _ _ h u hi w))
              (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by omega) z.low))
          · exact iff_of_false test (Nat.not_le_of_gt z.low)
          · exact z.cut _ u l
        · intro i m
          rcases List.mem_cons.mp m with rfl|x
          · exact ⟨lo,hi⟩
          · have := z.probes _ x;omega
    · rw [ite_eq_right pos]
      exact ⟨Nat.le_refl _,le,fun _ _ _ => by omega,by simp,by simp⟩

def find (p : Test) (n : Nat) := go p (n.log2+1) 0 n

theorem found (m : Up p 0 b) : Split p 0 b (b.log2+1) (find p b) :=
  complete (Nat.zero_le _) (by simpa using (Nat.lt_log2_self (n:=b))) m

end Planar.QBisect
