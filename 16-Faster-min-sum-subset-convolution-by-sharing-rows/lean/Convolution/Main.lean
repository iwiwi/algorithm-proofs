module

public import Convolution.Bitmasks
public import Convolution.Space

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- The finite program constructed by the cost derivation. -/
def algorithm : Program := Input.arrays.program

/-- Correctness, determinism, cumulative allocation and running time
for the named program on both branches. -/
theorem tables_correct :
    ∃ e : Nat,
    ∀ x : Input, ∃ (h : Table) (t : Nat),
      Exact x h ∧ Time algorithm x.memory (flat x.n h) t ∧
      Space algorithm x.memory (flat x.n h) (32*t) ∧
      t + x.ioCost ≤ (x.size + 2)^e * (rate x.n + 1) ∧
      (∀ fuel ≥ t, execute fuel algorithm x.memory = some (flat x.n h)) ∧
      ∀ y t', Time algorithm x.memory y t' → y = flat x.n h := by
  obtain ⟨d,h⟩ := Input.arrays.realized
  have w : Within Input.size (fun x => (x.size + 2)^d * (rate x.n + 1)) (fun x => rate x.n) :=
    ⟨d,fun _ => Nat.le_refl _⟩
  obtain ⟨e,g⟩ := w.add Input.io_bound
  refine ⟨e,fun x => ?_⟩
  obtain ⟨v,hv,hr⟩ := h x x.memory x.stored
  rw [show v = flat x.n x.solve from ints_exact hv] at hr
  exact ⟨x.solve,_,x.correct,hr,hr.space,g x,fun _ hf => hr.computes hf,fun _ _ u => u.unique hr⟩

/-- All valid pairs of input lists, with bitwise masks as indices. -/
theorem algorithm_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t : Nat),
      Convolution n f g h ∧ Time algorithm (arrays n b f g) (array h) t ∧
      Space algorithm (arrays n b f g) (array h) (32*t) ∧
      t + 2^n * (n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel algorithm (arrays n b f g) = some (array h)) ∧
      ∀ y t', Time algorithm (arrays n b f g) y t' → y = array h := by
  obtain ⟨e,he⟩ := tables_correct
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf hg fu gu
  obtain ⟨h,t,hc,hw,hs,ht,hy,hz⟩ := he x
  exact ⟨encode x.n h,t,hc.lists,hw,hs,ht,hy,hz⟩

end MSSC
