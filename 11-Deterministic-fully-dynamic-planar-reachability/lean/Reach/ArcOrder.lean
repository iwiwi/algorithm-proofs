module
public import Reach.ArcWidth

@[expose] public section

/-! A short-boundary permutation for arbitrary planar arc lists. No online operation needs to alter its embedding. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V E : Type} {G : Rel V} {J A B D : PredV E} {p q : E → V}
  {e f : E} {u v : V} {P Q Z : PredV V} {R : Nat}

theorem ratio_step {x y b : Nat} (l : 8*y ≤ 7*x) (g : x*7^(b+1) < 8^(b+1)) :
    y*7^b < 8^b := by
  apply Nat.lt_of_mul_lt_mul_left (a:=8)
  have m : 8*(y*7^b) = 8*y*7^b := (Nat.mul_assoc ..).symm
  have t : 7*x*7^b = x*7^(b+1) := by rw [Nat.pow_succ]; ac_rfl
  rw [m]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l) ?_
  rw [t,Nat.mul_comm 8,←Nat.pow_succ]
  exact g

theorem ratio_rounds {x b : Nat} (g : x < 2^b) : x*7^(6*b) < 8^(6*b) := by
  have p := Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (n:=6*b) (a:=7) (by decide))
  refine Nat.lt_of_lt_of_le p ?_
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

variable [Listed E] [Listed V]

theorem arc_schedule (a : allowed G) (s : both G) (k : clean G) (pos : 0 < R)
    (b : Nat) (J : PredV E) (c : carried G J p q) (h : size J * 7^b < 8^b) :
    ∃ L, Lists J L ∧ Width (pins p q) (b * (2*(size (endAt G)/R + 4*R))) L := by
  induction b generalizing J with
  | zero =>
    obtain ⟨L,t⟩ := listing J
    exact ⟨L,t,Width.tiny _ _ (by simp at h; rw [←t.size_eq]; omega)⟩
  | succ b ih =>
    by_cases n : 2 ≤ size J
    · obtain ⟨A,d⟩ := divide a s k pos c n
      obtain ⟨L,t,l⟩ := ih A (fun _ m => c _ (d.contained _ m)) (ratio_step d.left h)
      obtain ⟨K,u,r⟩ := ih (J ⊟ A) (fun _ m => c _ m.1) (ratio_step d.right h)
      refine ⟨_,listed_concat t u d.contained,?_⟩
      rw [Nat.succ_mul]
      exact l.append r (by rw [listed_shared t u]; exact d.border)
    obtain ⟨L,t⟩ := listing J
    exact ⟨L,t,Width.tiny _ _ (by rw [←t.size_eq]; omega)⟩

theorem arc_order (a : allowed G) (s : both G) (k : clean G) (pos : 0 < R)
    (c : carried G J p q) {b : Nat} (h : size J < 2^b) (z : size (endAt G) ≤ R^2) :
    ∃ L, Lists J L ∧ Width (pins p q) (60*b*R) L := by
  obtain ⟨L,t,w⟩ := arc_schedule a s k pos _ J c (ratio_rounds h)
  have l : size (endAt G) / R ≤ R := by
    apply (Nat.div_le_iff_le_mul pos).mpr
    rw [Nat.pow_two] at z; omega
  have cost : 6*b * (2*(size (endAt G) / R + 4*R)) ≤ 60*b*R := by
    refine Nat.le_trans (Nat.mul_le_mul_left (6*b) (show 2 * _ ≤ 10*R by omega)) ?_
    rw [←Nat.mul_assoc,Nat.mul_right_comm 6 b 10]; exact Nat.le_refl _
  exact ⟨L,t,fun _ _ e => Nat.le_trans (w _ _ e) cost⟩

end Reach.Paths
