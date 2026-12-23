module

public import Two.Query

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell Keys

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat}

/-- A subroutine may use its own size parameter provided it is bounded by
a fixed polynomial in the caller's. Neither size is passed as data. -/
def Work.adapt {o : I → Cell} (h : Work δ D m o) (e : J → I)
    (input : Fast δ E (fun j => D.input (e j))) (len : Poly E (fun j => D.size (e j))) :
    Work δ E (fun j => m (e j)) (fun j => o (e j)) := by
  apply (input.weaken (fun j => h.pos (e j))).thenDo
  refine ⟨h.code,?_⟩
  obtain ⟨k,w⟩ := h.bound
  obtain ⟨n,b⟩ := len
  refine ⟨(n+1)*k*n^(δ+1),fun j => ?_⟩
  obtain ⟨t,h,t₀⟩ := w (e j)
  have b₀ : D.size (e j) ≤ n*E.size j := by simpa using b j
  have c : D.size (e j) ≤ (n+1)*E.size j := by rw [Nat.succ_mul]; omega
  obtain ⟨y,g,s⟩ := h.reprice (v:=E.size j) c (by
    rw [Nat.mul_comm (D.size (e j))]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  refine ⟨y,g,Nat.le_of_mul_le_mul_left (Nat.le_trans s ?_) (D.pos (e j))⟩
  refine Nat.le_trans (Nat.mul_le_mul_left _ t₀) ?_
  change _ ≤ _*((n+1)*k*n^(δ+1)*scale E j δ*m (e j))
  unfold scale
  rw [show δ+2=δ+1+1 by omega,Nat.pow_succ,Nat.pow_succ (E.size j)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left k (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left b₀ (δ+1)))))) ?_
  rw [Nat.mul_pow]
  change _ ≤ _*((n+1)*k*n^(δ+1)*(E.size j^(δ+1)*E.size j)*m (e j))
  exact Nat.le_of_eq (by ac_rfl)

theorem Short.toShort {x : I → Int} (h : ∀ i, bits (x i) ≤ D.size i) :
    Short D x := (Poly.size _).mono h

end Two.Machine
