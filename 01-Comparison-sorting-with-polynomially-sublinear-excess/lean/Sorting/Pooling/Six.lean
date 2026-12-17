module

public import Sorting.Pooling.Credit

@[expose] public section

/-!
# Six consecutive passes with cumulative charges and unchanged unused pivots
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold Gear
namespace Program
variable {Z B M h σ C : ℝ} (q : Program Z B M h σ)
  {I Ω Q : Type} {f : Ω → Q → Bool} {g : I → Ω → ℝ} {P : Ω → Prop} {ω : Ω}
  {j d e : ℕ}

variable [Fintype I] [DecidableEq I] {x : Lot I (Label h j)} {y : Lot I (Label h (j+1))}

theorem next (hj : j+1 ≤ 6) (hm : (Fintype.card I:ℝ) = M)
    (hx : q.Stage C j g ω x d)
    (hy : (q.pass hj).process.Done x g ((q.pass hj).stop x) ω y e) :
    q.Stage C (j+1) g ω y (d+e) := by
  obtain ⟨_,_,hv,_,hc,ha⟩ := hx
  have hy₀ := hy
  obtain ⟨hp,⟨_,hy',hd,ht,_⟩,hh,hc',_⟩ := hy
  refine ⟨hp,hd,q.keep hv hy' ht,hh,hc',?_⟩
  obtain ⟨u,hu,hs,he⟩ := Process.charge_le (a := (q.pass hj).process)
    (q.later _ hj) hm hy₀
  have h₁ : (u.card:ℝ) ≤ M := (Nat.cast_le.mpr (card_le_univ _)).trans_eq hm
  have h₂ := q.unused hj h₁ hv hy' hs
  have h₃ := q.withdraw hj hv hy'
  have h₄ := Lot.size_le q.mp.le (q.s.quota_cap q.r.n (Nat.le_of_succ_le hj)) hc
  dsimp only [Pass.process,pass] at he
  rw [Nat.cast_add,Nat.cast_succ]
  linarith only [ha,he,h₂,h₃,mul_le_mul_of_nonneg_left h₄ q.r.bp.le,q.pay]

theorem execute (hj : j ≤ 6) (hm : (Fintype.card I:ℝ) = M)
    (c : Oracle f P g) {d₀ : ℕ}
    (beginning : Game f P (fun ω x d => q.Stage C 0 g ω x (d₀+d))) :
    Game f P (fun ω x d => q.Stage C j g ω x (d₀+d)) := by
  induction j with
  | zero => exact beginning
  | succ j ih =>
    apply (ih (Nat.le_of_succ_le hj)).bind
    intro x d
    by_cases ht : ∃ ω, P ω ∧ q.Stage C j g ω x (d₀+d)
    · obtain ⟨ω,_,hw,hd,_,hh,hc,_⟩ := ht
      have hf : (q.pass hj).process.Fits x := ⟨hd,hh,hc⟩
      have hp : ∀ ω, P ω ∧ q.Stage C j g ω x (d₀+d) → Proper B g ω x.z := fun _ h => h.2.1
      have ho := (q.pass hj).rules hf (c.restrict (fun _ h => h.1)) (fun i => (hw i).1) hp
      apply (Process.run hf ho (q.tag _) hp).mono (fun _ h => h)
      exact fun _ h _ _ hy => by rw [←Nat.add_assoc];exact q.next hj hm h.2 hy
    · exact Game.done ⟨x.z,∅,fun _ => q.tag _,∅⟩ (fun ω h => (ht ⟨ω,h⟩).elim)

end Program

end
end Sorting.Pooling
