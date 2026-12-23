module

public import Fast.CAssembly

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512

def reduceCost (l m v r t c p : ℕ) :=
  (c+3*m*(r+1)+1) + (t*localCost l p (c+m*v+1)+t+1) + 1

theorem rank_bound {m v r d : ℕ} (h : m*r*d ≤ v) (hv : 0 < v) (c : ℕ) :
    rkcost v r m d c ≤ v*(c+3*m*(r+1)+1) := by
  have hr : r ≤ v*r := by simpa using Nat.mul_le_mul_right r hv
  calc
    _ = m*r*d*c + (v*(m*(2*r+3)+1)+m*r) := by unfold rkcost; ring
    _ ≤ v*c + (v*(m*(2*r+3)+1)+m*(v*r)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
    _ = _ := by ring

variable {F I J R W : Type} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype R] [Fintype W]
  {T : Mat F R W} {l c p : ℕ}

open Letters

/-- A reduction costing only a constant number of smaller pencils for fixed l. -/
theorem reduce_letters {q : ℕ} (h2 : (2:F) ≠ 0) (hf : Large F l)
    (hf' : Large F q) (hl : l%2=1) (hq : 0 < q)
    (hr : Fintype.card J * (l*q+1)^(l/2) * (l*q+2) ≤ q^l)
    (hc : Rate (axisH F I) c)
    (hp : ∀ z : Slots l q → F, Encoded T (wave I z) p) (b : J → F) :
    Encoded (double T (idm F (Label l q) ⊠ power (Slots l q) (axisH F I))) (wave I b)
      (reduceCost l (Fintype.card J) (q^l) ((l*q+1)^(l/2)) (2^l) c p) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a,hs,h⟩ := cover hl hf q
  obtain ⟨e1,e2,_,e4⟩ := sizes l q 0
  have he : Fintype.card J * Fintype.card (Term l q) * (Fintype.card (Slots l q)+1)
      ≤ Fintype.card (Label l q) := by
    rw [e1,e2,Fintype.card_option,e4]
    exact hr
  have hu : Rate (full I (letters hl) (lm F l q ⊚ rm F l q) b)
      (c+3*Fintype.card J*(Fintype.card (Term l q)+1)+1) := by
    rw [Rate,Mat.Costs,full_act,Fintype.card_prod]
    apply (rank_pencil hc _ _ _ _).more
    rw [Fintype.card_option,mul_comm (Fintype.card (Label l q)),mul_assoc]
    exact Nat.mul_le_mul_left _ (rank_bound he Fintype.card_pos _)
  have hz := turn_pair (T:=T) (power_square h2) (assemble_pair h2 (letters hl) b _ a h)
    (Encoded.plain hu) (Encoded.sum (fun k => (Classical.choice (hs k)).encode h2 hf' hc hp b))
  rw [e1,e2,Fintype.card_finset,Fintype.card_fin] at hz
  exact hz

end Fast.Cascade
