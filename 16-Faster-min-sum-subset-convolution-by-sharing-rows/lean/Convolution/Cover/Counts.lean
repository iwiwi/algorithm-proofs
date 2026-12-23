module

public import Convolution.Cover.Pack
public import Convolution.Cover.Ranks

@[expose] public section
set_option autoImplicit false

/-!
Count masks by the three colors of an ordered cut. For covering two
blocks independently we will also need the largest summand in a
Vandermonde sum. The algorithm can enumerate every sufficiently large
summand, so no maximization primitive is required.
-/

namespace MSSC

theorem mass_cube_add (a b : Nat) (f : Mask → Nat) :
    mass (cube (a+b)) f =
      mass (cube a) (fun u => mass (cube b) (fun v => f (u++v))) := by
  induction a generalizing f with
  | zero => simp [cube,draws]
  | succ a ih =>
    rw [Nat.succ_add,cube_succ,cube_succ a]
    simp only [mass_append,mass_map,List.cons_append,ih]

theorem binom_join (a b i j : Nat) : binom a i * binom b j ≤ binom (a+b) (i+j) := by
  rw [binom_sum,binom_sum,binom_sum,mass_mul,mass_cube_add]
  apply mass_le
  intro u _
  apply mass_le
  intro v _
  by_cases h : pop u = i <;> by_cases e : pop v = j <;> simp [h,e]

theorem mass_max {A : Type} {l : List A} (h : 0 < l.length) (f : A → Nat) :
    ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : 0 < l.length
    · obtain ⟨a,ha,he⟩ := ih e
      by_cases u : f x ≤ f a
      · refine ⟨a,List.mem_cons_of_mem x ha,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|g
        · exact u
        · exact he _ g
      · refine ⟨x,List.mem_cons_self ..,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|g
        · exact Nat.le_refl _
        · exact Nat.le_trans (he _ g) (by omega)
    · simp [show l=[] by exact List.eq_nil_of_length_eq_zero (by omega)]

theorem binom_allocate {a b k N : Nat} (h : k ≤ a+b) (g : a+b ≤ N) :
    ∃ i, i ≤ k ∧ i ≤ a ∧ k-i ≤ b ∧
      binom (a+b) k ≤ (N+1)*(binom a i * binom b (k-i)) := by
  let v := List.range (k+1)
  let f i := binom a i * binom b (k-i)
  have lim : binom (a+b) k ≤ mass v f := by
    simp only [f,binom_sum,mass_mul,mass_cube_add]
    rw [mass_swap v]
    apply mass_le
    intro u _
    rw [mass_swap v]
    apply mass_le
    intro w _
    rw [pop_append]
    split
    · rename_i ht
      apply Nat.le_trans _ (mass_mem_le (show pop u ∈ v from List.mem_range.mpr (by omega)) _)
      simp [show k-pop u=pop w by omega]
    · exact Nat.zero_le _
  obtain ⟨i,hi,he⟩ := mass_max (show 0 < v.length by simp [v]) f
  have hb : binom (a+b) k ≤ (N+1)*f i :=
    Nat.le_trans (Nat.le_trans lim (mass_bound he))
      (Nat.mul_le_mul_right _ (by simp [v]; omega))
  refine ⟨i,Nat.le_of_lt_succ (List.mem_range.mp hi),?_,?_,hb⟩
  · apply Nat.le_of_not_lt; intro ha
    have := binom_pos h
    simp [f,binom_empty ha] at hb
    omega
  · apply Nat.le_of_not_lt; intro ha
    have := binom_pos h
    simp [f,binom_empty ha] at hb
    omega

theorem meet_cut {a b s : Mask} (h : Cut a b s) (D : Mask) :
    pop (meet D a) + pop (meet D b) = pop (meet D s) := by
  induction h generalizing D with
  | nil => cases D <;> rfl
  | outside _ ih | left _ ih | right _ ih =>
    cases D with
    | nil => rfl
    | cons x D => have := ih D; cases x <;> simp [ih] <;> omega

theorem meet_diff_pop {a b : Mask} (h : a.length = b.length) :
    pop (diff a b) + pop (meet a b) = pop a := by
  rw [← (extract_pop b a).1,← (extract_pop b a).2,extract_sum h]

theorem meet_join {u a : Mask} (h : u.length = a.length) (v b : Mask) :
    meet (u++v) (a++b) = meet u a ++ meet v b := by
  induction u generalizing a with
  | nil => rw [List.eq_nil_of_length_eq_zero h.symm]; rfl
  | cons x u ih =>
    cases a with
    | nil => simp at h
    | cons y a => simp [ih (by simpa using h : u.length = a.length)]

theorem triple_count {a b s : Mask} (h : Cut a b s) (x y z : Nat) :
    mass (cube s.length) (fun D => rankHit (pop (meet D a)) x *
      rankHit (pop (meet D b)) y * rankHit (pop (diff D s)) z) =
      binom (pop a) x * binom (pop b) y * binom (s.length-pop s) z := by
  induction h generalizing x y z with
  | nil =>
    cases x <;> cases y <;> cases z <;>
      simp [cube,draws,meet,diff,rankHit,binom_zero,binom_empty]
  | @outside a b s h ih =>
    have hl := pop_le s
    cases z <;> simp [cube_succ,show s.length+1-pop s=s.length-pop s+1 by omega,
      binom_zero,binom_step,ih,Nat.mul_add]
  | left h ih =>
    cases x <;> simp [cube_succ,binom_zero,binom_step,ih,Nat.add_mul]
  | right h ih =>
    cases y <;> simp [cube_succ,binom_zero,binom_step,ih,Nat.mul_add,Nat.add_mul]

end MSSC
