module

public import Sorting.Pooling.Compare

@[expose] public section

/-!
# The rule for the next group as a deterministic comparison tree
-/

namespace Sorting.Pooling.Gear
open Finset

noncomputable section


open scoped Classical
open Fold
namespace Pass
variable {B h Z M σ : ℝ} {j : ℕ} {I Ω Q : Type} [DecidableEq I] (a : Pass B h Z M σ j)
  {x : Lot I (Label h j)} {u v : Finset I} {w : Label h (j+1) → ℝ}
  {g : I → Ω → ℝ} {P : Ω → Prop} {f : Ω → Q → Bool}
  {z : Span} {d : ℕ} {p : I}

theorem rules (hx : a.process.Fits x) (c : Oracle f P g)
    (hz : ∀ i, Ready B (x.z i)) (hp : ∀ ω, P ω → Proper B g ω x.z) :
    a.process.Rules x f P g (a.stop x) := by
  intro u hu v hv hn w hw
  obtain ⟨p,he,hl,hg⟩ := a.pilot hx c hz hp hu hn hw
  apply hg.bind
  intro z d
  by_cases hs : a.path x p u w z d
  · obtain ⟨ht,h₁,h₂,hc⟩ := hs
    rcases hc with hc|⟨hc,i,hi,hd⟩
    · apply Game.done (a.shortAct p z x)
      exact fun _ h => by rw [add_zero];exact a.short_ok he hl ht h₁ h.2.1 hc
    obtain ⟨y⟩ := a.select hx hu (hv he) hz hw ht h₁ h₂ hi hd
    exact y.play (c.restrict (fun _ h => h.1)) (fun ω h => hp ω h.1) he hl
      (fun _ h => h.2.1) hc
  exact Game.done (a.shortAct p z x) (fun _ h => (hs h.2.2).elim)

end Pass

end
end Sorting.Pooling.Gear
