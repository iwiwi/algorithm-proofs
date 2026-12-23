module

public import Convolution.Stream.Semantics
public import Convolution.Flow.Evaluates

@[expose] public section
set_option autoImplicit false

/-! Size invariants at every recursive boundary and agreement with
sequential evaluation. No parallel calls are needed. -/

namespace MSSC
variable {p : Schedule} {m b d n t s : Nat} {f g h : List Int}

theorem decode_array (l : List Int) : decodeList (array l) = l := by
  rw [decodeList,array,Datum.get_items,List.map_map]
  exact List.map_id _

theorem BlockFits.glue (hf : BlockFits n b f) (hg : BlockFits n b g) :
    BlockFits (n+1) b (f++g) := by
  refine ⟨by simp [hf.1,hg.1,Nat.pow_succ]; omega,?_⟩
  intro v h
  exact (List.mem_append.mp h).elim (hf.2 v) (hg.2 v)

theorem BlockFits.halves (hf : BlockFits (n+1) b f) :
    BlockFits n b (f.take (2^n)) ∧ BlockFits n b (f.drop (2^n)) := by
  have hl := hf.1
  rw [Nat.pow_succ] at hl
  exact ⟨⟨by rw [List.length_take]; omega,fun v hv => hf.2 v (List.mem_of_mem_take hv)⟩,
    ⟨by rw [List.length_drop]; omega,fun v hv => hf.2 v (List.mem_of_mem_drop hv)⟩⟩

theorem BlockFits.minima (hf : BlockFits n b f) (hg : BlockFits n b g) :
    BlockFits n b (f.zipWith min g) := by
  refine ⟨by simp [hf.1,hg.1],?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  rw [List.getElem_zipWith,Int.min_def]
  split
  · exact hf.2 _ (List.getElem_mem _)
  · exact hg.2 _ (List.getElem_mem _)

theorem BlockFits.atIndex (hf : BlockFits n b f) (i : Nat) :
    (f.getD i 0).natAbs < 2^b := by
  rw [List.getD_eq_getElem?_getD]
  cases he : f[i]? with
  | none => exact Nat.pow_pos (by decide)
  | some v => exact hf.2 _ (List.mem_of_getElem? he)

theorem Convolution.fits (hc : Convolution n f g h)
    (hf : BlockFits n b f) (hg : BlockFits n b g) : BlockFits n (b+1) h := by
  refine ⟨hc.1,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  obtain ⟨j,_,_,he⟩ := (hc.2 i (hc.1 ▸ hi)).1
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at he
  rw [he,Nat.pow_succ]
  apply Nat.lt_of_le_of_lt (Int.natAbs_add_le ..)
  have := hf.atIndex j
  have := hg.atIndex (i-j)
  omega

theorem Stages.bounded (h0 : Stages p m b d f g h t s) :
    BlockFits (m+d) b f ∧ BlockFits (m+d) b g ∧ BlockFits (m+d) (b+1) h := by
  induction h0 with
  | leaf hf hg hh _ => exact ⟨hf,hg,hh⟩
  | split _ _ _ h₀ h₁ h₂ =>
    exact ⟨h₀.1.glue h₁.1,h₀.2.1.glue h₂.2.1,h₀.2.2.glue (h₁.2.2.minima h₂.2.2)⟩

theorem halves_eq (hf : BlockFits n b f) (g : List Int) :
    (f++g).take (2^n) = f ∧ (f++g).drop (2^n) = g := by
  rw [← hf.1]
  exact ⟨List.take_left,List.drop_left⟩

theorem Stages.evaluates (h0 : Stages p m b d f g h t s) :
    ∀ fuel ≥ t, stream p fuel m b d f g = some h := by
  induction h0 with
  | leaf _ _ _ ht =>
    intro fuel hf
    rw [stream,ht.evaluates (b:=fuel) (by omega)]
    simp only [Option.map_some,decode_array]
  | @split d t₀ t₁ t₂ s₀ s₁ s₂ f₀ f₁ g₀ g₁ u v w h₀ h₁ h₂ ih₀ ih₁ ih₂ =>
    intro fuel hf
    have a := halves_eq h₀.bounded.1 f₁
    have c := halves_eq h₀.bounded.2.1 g₁
    rw [stream]
    simp only [a.1,a.2,c.1,c.2,ih₀ fuel (by omega),ih₁ fuel (by omega),ih₂ fuel (by omega)]
    rfl

end MSSC
