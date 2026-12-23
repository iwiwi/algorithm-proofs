module

public import Convolution.Witness.Order

@[expose] public section
set_option autoImplicit false

namespace MSSC.Witness
variable {n : Nat} {f g z : List Int}

theorem at_answer (hf : f.length = 2^n) (hg : g.length = 2^n)
    (hc : Convolution n (left n f) (right n g) z)
    {s : Nat} (hs : s < 2^n) :
    let value := fun u => f.getD u 0 + g.getD (s-u) 0
    ∃ j ≤ s, j &&& s = j ∧ (low n z).getD s 0 = (j : Int) ∧
      (high n z).getD s 0 = value j ∧
      (∀ u ≤ s, u &&& s = u → (high n z).getD s 0 ≤ value u) ∧
      ∀ u ≤ s, u &&& s = u → (high n z).getD s 0 = value u → j ≤ u := by
  obtain ⟨⟨j,hj,hm,hz⟩,he⟩ := hc.2 s hs
  have hv : s < z.length := hc.1.symm ▸ hs
  dsimp only at hz he
  rw [combine hf hg hs hj] at hz
  dsimp only
  have hi := unpack (f.getD j 0 + g.getD (s-j) 0) (Nat.lt_of_le_of_lt hj hs)
  rw [low,high,at_map 0 _ hv,at_map 0 _ hv,hz,hi.1,hi.2]
  refine ⟨j,hj,hm,rfl,rfl,?_,?_⟩
  · intro u hu hm'
    have hx := he u hu hm'
    rw [hz,combine hf hg hs hu] at hx
    have h := Int.ediv_le_ediv (radix_pos n) hx
    rwa [hi.1,(unpack _ (Nat.lt_of_le_of_lt hu hs)).1] at h
  · intro u hu hm' hy
    have hx := he u hu hm'
    rw [hz,combine hf hg hs hu,hy] at hx
    omega

theorem decode (hf : f.length = 2^n) (hg : g.length = 2^n)
    (hc : Convolution n (left n f) (right n g) z) :
    Convolution n f g (high n z) ∧ LeastWitness n f g (high n z) (low n z) := by
  refine ⟨⟨by simp [high,hc.1],?_⟩,⟨by simp [low,hc.1],?_⟩⟩
  · intro s hs
    obtain ⟨j,hj,hm,_,hi,hv,_⟩ := at_answer hf hg hc hs
    exact ⟨⟨j,hj,hm,hi⟩,hv⟩
  · intro s hs
    obtain ⟨j,hj,hm,hl,hi,_,hw⟩ := at_answer hf hg hc hs
    exact ⟨j,hj,hm,hl,hi,hw⟩

end MSSC.Witness
