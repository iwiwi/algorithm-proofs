module

public import RangeMode.FiberShatter

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

/-- Multigraph with query identifiers as edges. A pair that reads
one cell twice becomes a loop. -/
structure Graph where
  N : Nat
  S : Nat
  u : Data
  v : Data
  fu : ∀ i < N, u i < S
  fv : ∀ i < N, v i < S

namespace Graph

def Local (g : Graph) (k : Nat) := ∀ es vs : Bag, es.Nodup → es.length < k →
  (∀ e ∈ es, e < g.N ∧ g.u e ∈ vs ∧ g.v e ∈ vs) → es.length ≤ vs.length

end Graph

namespace Lookup
variable {p : Panel}

def graph (z : Lookup p) : Graph := ⟨p.q,z.S,z.left,z.right,z.fl,z.fr⟩

theorem local_ok (z : Lookup p) : z.graph.Local (2^(p.l+1)) := by
  intro es vs he hl h
  classical
  have hp : 0 < p.w := Nat.lt_trans (by decide) p.hw
  have hh (i : Nat) : ∃ m, p.valid m ∧ ∀ a ∈ es, p.get m a = chosen p.w es i a :=
    Panel.prescribe he (fun e hg => (h e hg).1) hl (chosen_lt hp es i)
  let m : Nat → Data := fun i => Classical.choose (hh i)
  let key := fun i => word p.w (z.store (m i)) vs
  have spec (i : Nat) : p.valid (m i) ∧ ∀ a ∈ es, p.get (m i) a = chosen p.w es i a :=
    Classical.choose_spec (hh i)
  have hv (i : Nat) := z.fw (m i) (spec i).1
  have hq : p.w^es.length ≤ p.w^vs.length := by
    have hi : total (p.w^es.length) (fun _ => bit true) = p.w^es.length := by
      rw [total_const]; exact Nat.mul_one _
    rw [← hi]
    apply Mix.injective_count (key := key) (fun i _ => word_lt (hv _) vs)
    intro i hi j hj _ _ hk
    have heq := word_eq (x := vs) (hv i) (hv j) hk
    apply chosen_eq hp he hi hj
    intro a ha
    obtain ⟨ha',h₁,h₂⟩ := h a ha
    rw [← (spec i).2 _ ha,← (spec j).2 _ ha,← z.ok _ (spec i).1 a ha',
      ← z.ok _ (spec j).1 a ha',heq (z.left a) h₁,heq (z.right a) h₂]
  exact (Nat.pow_le_pow_iff_right p.hw).mp hq

end Lookup

end RangeMode.Fiber
