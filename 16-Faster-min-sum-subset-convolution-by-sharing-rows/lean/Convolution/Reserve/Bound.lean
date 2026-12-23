module

public import Convolution.Reserve.Minimum
public import Convolution.Space

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

def tick (e n b : Nat) := (n+b+2)^e*(2^n+1)
def budget (e n b : Nat) := overhead n b + 32*tick e n b
def multiplier (e n b : Nat) := 128*(n+b+2)^3+64*(n+b+2)^e

theorem budget_le (e n b : Nat) : budget e n b ≤ multiplier e n b * 2^n := by
  rw [budget,multiplier,Nat.add_mul,overhead,Nat.mul_right_comm 128 (2^n)]
  apply Nat.add_le_add_left
  have h : 2^n+1 ≤ 2*2^n := by have : 0 < 2^n := Nat.pow_pos (by decide); omega
  rw [tick]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  exact Nat.le_of_eq (by rw [show 64=32*2 by decide];ac_rfl)

theorem scaled (e n b : Nat) : (gear n+1)*budget e n b ≤ multiplier e n b * passWork n := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (budget_le ..))
  unfold passWork
  exact Nat.le_of_eq (Nat.mul_left_comm ..)

theorem polynomial (e : Nat) : ∃ d, ∀ n b, multiplier e n b * 6 ≤ (n+b+2)^d := by
  have h := (Poly.base (fun x : Nat => x)).add (.const 2)
  obtain ⟨k,hk⟩ := (((Poly.const 128).mul (h.pow 3)).add
    ((Poly.const 64).mul (h.pow e))).mul (.const 6)
  exact ⟨k,fun n b => hk (n+b)⟩

theorem stages :
    ∃ e, ∀ (x : Input) (j : Nat), j ≤ passes x.n → ∀ h, BlockFits x.n (x.b+1) h →
    ∃ t s, Passes program x.n x.b (F x) (G x) j h (merge x j h) t s ∧
      t ≤ (j+1) * ((gear x.n+1)*budget e x.n x.b) ∧ s ≤ budget e x.n x.b := by
  obtain ⟨e,he⟩ := run
  refine ⟨e,?_⟩
  intro x j hj
  induction j with
  | zero =>
    intro h hh
    refine ⟨_,_,.done hh,?_,Nat.le_add_right ..⟩
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | succ j ih =>
    intro h hh
    have g := he x j hj
    obtain ⟨t,s,hr,ht,hs⟩ := ih (by omega) _ (hh.minima (fitsOut x j))
    refine ⟨_,_,.step hj (fitsF x) (fitsG x) hh (fitsOut x j) g hr,?_,
      Nat.max_le.mpr ⟨Nat.le_refl _,hs⟩⟩
    rw [Nat.succ_mul (j+1),Nat.add_comm ((j+1)*_)]
    apply Nat.add_le_add _ ht
    change overhead x.n x.b + (gear x.n+1)*tick e x.n x.b ≤ _
    rw [budget,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))

end MSSC.Reserve

namespace MSSC

/-- Full cost of forming all passes and merging them sequentially. -/
theorem batched_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t s : Nat),
      Convolution n f g h ∧
      Passes Reserve.program n b f g (passes n) (ceilingArray n b) h t s ∧
      t ≤ (n+b+2)^e*(passRate n + 1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, repeatPass Reserve.program fuel n b f g (passes n) (ceilingArray n b) = some h) ∧
      ∀ y t' s', Passes Reserve.program n b f g (passes n) (ceilingArray n b) y t' s' → y = h := by
  obtain ⟨e,he⟩ := Reserve.stages
  obtain ⟨d,hd⟩ := Reserve.polynomial e
  refine ⟨d,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf hg fu gu
  obtain ⟨t,s,r,ht,hs⟩ := he x (passes x.n) (Nat.le_refl _) _ (Reserve.ceiling _ _)
  refine ⟨_,t,s,Reserve.correct x,r,?_,?_,r.evaluates,fun _ _ _ h => h.unique r⟩
  · apply Nat.le_trans ht
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Reserve.scaled ..))
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Reserve.pass_le _))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hd ..)
  · apply Nat.le_trans hs
    apply Nat.le_trans (Reserve.budget_le ..)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide)) (hd ..))

end MSSC
