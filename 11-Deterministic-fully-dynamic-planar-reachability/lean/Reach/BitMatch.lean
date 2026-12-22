module
public import Reach.BitPorts

@[expose] public section

/-! Exactness, uniqueness and length bounds for the comparison tokens. -/
namespace Reach.Compare
open Alg Word
variable {x y z w i j k m n : Nat} {I X Y Z : Type} {Γ : Env I} {a b : I → Nat}

theorem joint_exists (i : Nat) (h : x < y) : ∃ v, joint i x y v := by
  induction x using Nat.strongRecOn generalizing i y with
  | ind x ih =>
    by_cases e : x = 0
    · exact ⟨(i,0),(low_at ..).mpr (.inl ⟨rfl,.inl ⟨e,rfl⟩⟩),
        (high_at ..).mpr ⟨by omega,.inl ⟨rfl,.inl rfl⟩⟩⟩
    by_cases t : x/2 = y/2
    · exact ⟨(i,x/2+1),(low_at ..).mpr (.inl ⟨rfl,.inr ⟨e,by omega,rfl⟩⟩),
        (high_at ..).mpr ⟨by omega,.inl ⟨rfl,.inr ⟨by omega,by omega⟩⟩⟩⟩
    obtain ⟨⟨a,b⟩,u,v⟩ := ih (x/2) (by omega) (y:=y/2) (i+1) (by omega)
    exact ⟨(a,b),(low_at ..).mpr (.inr ⟨e,u⟩),(high_at ..).mpr ⟨by omega,.inr v⟩⟩

theorem joint_unique {v u : Port} (h : joint i x y v) (k : joint i x y u) : v = u := by
  obtain ⟨j,l⟩ := v
  obtain ⟨a,b⟩ := u
  induction x using Nat.strongRecOn generalizing i y with
  | ind x ih =>
    by_cases w : j = i
    · subst j
      have q := joint_head h
      by_cases e : a = i
      · subst a; have := joint_head k; exact Prod.ext rfl (by dsimp; omega)
      obtain ⟨m,_,t⟩ := joint_tail k e
      have := joint_order t
      omega
    obtain ⟨m,_,t⟩ := joint_tail h w
    by_cases e : a = i
    · subst a; have := joint_head k; have := joint_order t; omega
    exact ih _ (by omega) t (joint_tail k e).2.2

theorem low_distinct (i x : Nat) : (low i x).Nodup := by
  induction x using Nat.strongRecOn generalizing i with
  | ind x ih =>
    rw [low]
    split
    · simp
    rename_i e
    have k := ih (x/2) (by omega) (i+1)
    split
    · exact List.nodup_cons.mpr ⟨fun m => Nat.not_succ_le_self _ (low_after m),k⟩
    exact k

theorem high_distinct (i y : Nat) : (high i y).Nodup := by
  induction y using Nat.strongRecOn generalizing i with
  | ind y ih =>
    rw [high]
    split
    · simp
    rename_i e
    have k := ih (y/2) (by omega) (i+1)
    have h (v) : (i,v) ∉ high (i+1) (y/2) := fun m => Nat.not_succ_le_self _ (high_after m)
    split
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨h _,k⟩⟩
      simp [h]
    exact List.nodup_cons.mpr ⟨h _,k⟩

theorem port_bound (i : Nat) (h : x < 2^k) :
    (low i x).length ≤ k+1 ∧ (high i x).length ≤ 2*k := by
  induction k generalizing i x with
  | zero =>
    have e : x = 0 := by simpa using h
    rw [low,high,ite_eq_left e,ite_eq_left e]; simp
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨a,b⟩ := ih (x:=x/2) (i+1) (by omega)
    rw [low,high]
    split <;> simp <;> split <;> simp <;> split <;> simp <;> omega

end Reach.Compare
