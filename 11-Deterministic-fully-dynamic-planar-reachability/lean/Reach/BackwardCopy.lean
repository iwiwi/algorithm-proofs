module
public import Reach.ShiftBuffer

@[expose] public section

/-! The backwards copy preserves the graph size, count and all high memory, allowing arbitrary overlap. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

theorem reverse_copy (d : 5 ≤ D) (t : M 0 = 5+i+1) (r : D+i < s) (m : s ≤ 2^w) :
    ∃ N, Exec w s (reverseLoop D) M (8*(i+1)) N ∧
      (∀ j, j ≤ i → N (D+j) = M (5+j)) ∧
      ∀ j, 3 ≤ j → (j < D ∨ D+i < j) → N j = M j := by
  induction i generalizing M with
  | zero =>
    obtain ⟨N,e,f,g,h,k⟩ := reverse_one d t r m
    refine ⟨N,.stop e (by omega) (by omega) (by omega),?_,?_⟩
    · intro j v; have := Nat.eq_zero_of_le_zero v; subst j; exact h
    intro j l w; exact k j l (by omega)
  | succ i ih =>
    obtain ⟨N,e,f,g,h,k⟩ := reverse_one d t r m
    obtain ⟨Q,u,c,p⟩ := ih (M:=N) (by omega) (by omega)
    have a : Exec w s (reverseLoop D) M (7+1+8*(i+1)) Q :=
      .again e (by omega) (by omega) (by omega) u
    rw [show 7+1+8*(i+1) = 8*(i.succ+1) by omega] at a
    refine ⟨_,a,?_,?_⟩
    · intro j l
      by_cases b : j ≤ i
      · exact (c j b).trans (k _ (by omega) (by omega))
      have eq : j = i.succ := by omega
      subst j; exact (p _ (by omega) (by omega)).trans h
    intro j l z
    exact (p j l (by omega)).trans (k j l (by omega))

theorem shift_head (d : 5 ≤ D) (cnt : M 4 = i) (r : D+2*i < s) (m : s ≤ 2^w) :
    ∃ N, Exec w s (.lit 0 2 ;; .calc .times 0 4 0 ;; .lit 1 5 ;; .calc .plus 0 0 1)
      M 4 N ∧ N 0 = 5+2*i ∧ N 1 = 5 ∧ ∀ j, 3 ≤ j → N j = M j := by
  have a := word_lit (s:=s) w M 0 2 (by omega) (by omega)
  let U := put M 0 2
  have b := op_at (s:=s) w U .times 0 4 0 (2*i) (by omega) (by omega) (by omega)
    (by simp) (by simp [U,put,cnt,binary,Nat.mul_comm]) (by omega)
  let V := put U 0 (2*i)
  have c := word_lit (s:=s) w V 1 5 (by omega) (by omega)
  let Y := put V 1 5
  have e := op_at (s:=s) w Y .plus 0 0 1 (5+2*i) (by omega) (by omega) (by omega)
    (by simp) (by simp [Y,V,put,binary,Nat.add_comm]) (by omega)
  refine ⟨_,.seq a (.seq b (.seq c e)),put_eq ..,by simp [Y,put],?_⟩
  intro j t
  simp [Y,V,U,put,show j ≠ 0 by omega,show j ≠ 1 by omega]

theorem shift_ready (d : 5 ≤ D) (cnt : M 4 = i) (r : D+2*i < s) (m : s ≤ 2^w)
    {l : List Nat} (s₁ : Flat M 5 l) (s₂ : l.length = 2*i) :
    ∃ N, Spent w s (shift D) M N (16*i+7) ∧ Flat N D l ∧ N 3 = M 3 ∧ N 4 = i := by
  obtain ⟨N,e,f,g,h⟩ := shift_head d cnt r m
  have q : Flat N 5 l := s₁.same (fun j t _ => h j (by omega))
  cases eq : 2*i with
  | zero =>
    have p : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    exact ⟨_,⟨_,.seq e (.yes (by omega) (by omega) (by omega) .skip),
      by omega⟩,flat_empty _ _,h _ (by decide),(h _ (by decide)).trans cnt⟩
  | succ t =>
    obtain ⟨Q,z,v,x⟩ := reverse_copy (i:=t) d (M:=N) (by omega) (by omega) m
    refine ⟨Q,⟨_,.seq e (.no (by omega) (by omega) (by omega) z),
      by omega⟩,?_,(x _ (by decide) (by omega)).trans (h _ (by decide)),
      (x _ (by decide) (by omega)).trans ((h _ (by decide)).trans cnt)⟩
    intro j l; exact (v j (by omega)).trans (q _ l)

end Reach.Word
