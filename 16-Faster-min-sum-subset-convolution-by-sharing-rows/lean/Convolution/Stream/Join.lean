module

public import Convolution.Stream.Evaluate

@[expose] public section
set_option autoImplicit false

/-! Recombine the three smaller instances. The leading bit is outside
the output, on the left, or on the right. -/

namespace MSSC
namespace Halves

variable {n b : Nat} {f g h u v w f₀ f₁ g₀ g₁ : List Int} {s : Mask}

def atMask (l : List Int) (a : Mask) := l.getD (index a) 0

def optimal (f g h : List Int) (s : Mask) : Prop :=
  (∃ a c, Cut a c s ∧ atMask h s = atMask f a + atMask g c) ∧
  ∀ a c, Cut a c s → atMask h s ≤ atMask f a + atMask g c

theorem at_length (hc : Convolution n f g h) (hs : s.length=n) : optimal f g h s := by
  have ht := index_lt s
  rw [hs] at ht
  obtain ⟨⟨i,hi,hm,he⟩,hl⟩ := hc.2 _ ht
  obtain ⟨a,ha,rfl⟩ := index_surjective n i (Nat.lt_of_le_of_lt hi ht)
  obtain ⟨c,hc⟩ := cut_of_and (ha.trans hs.symm) hm
  have h0 := hc.index_spec.2
  dsimp only at he hl
  rw [show index s - index a = index c by omega] at he
  refine ⟨⟨a,c,hc,he⟩,?_⟩
  intro l r e
  obtain ⟨hw,hw'⟩ := e.index_spec
  have ht := hl (index l) (by omega) hw
  rw [show index s - index l = index r by omega] at ht
  exact ht

theorem of_optimal (hh : h.length = 2^n) (ho : ∀ s : Mask, s.length=n → optimal f g h s) :
    Convolution n f g h := by
  refine ⟨hh,?_⟩
  intro i hi
  obtain ⟨s,hs,rfl⟩ := index_surjective n i hi
  obtain ⟨⟨a,c,hc,he⟩,hl⟩ := ho s hs
  have h0 := hc.index_spec
  dsimp only
  constructor
  · refine ⟨index a,by omega,h0.1,?_⟩
    rw [show index s - index a = index c by omega]
    exact he
  · intro j hj hm
    obtain ⟨l,ha,rfl⟩ := index_surjective n j (Nat.lt_of_le_of_lt hj hi)
    obtain ⟨r,hw⟩ := cut_of_and (ha.trans hs.symm) hm
    have he := hw.index_spec.2
    rw [show index s - index l = index r by omega]
    exact hl _ _ hw

theorem low (hf : f.length = 2^n) (g : List Int) (hs : s.length=n) :
    atMask (f++g) (false::s) = atMask f s := by
  have hi := index_lt s
  rw [hs] at hi
  simp only [atMask,index,Bool.toNat_false,Nat.mul_zero,Nat.zero_add,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : index s < f.length)]

theorem high (hf : f.length = 2^n) (g : List Int) (hs : s.length=n) :
    atMask (f++g) (true::s) = atMask g s := by
  simp only [atMask,index,Bool.toNat_true,Nat.mul_one,hs,← hf,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem paired (hf : f.length = 2^n) (hg : g.length=2^n) (hs : s.length=n) :
    atMask (f.zipWith min g) s = min (atMask f s) (atMask g s) := by
  have hi := index_lt s
  rw [hs] at hi
  simp only [atMask,List.getD_eq_getElem?_getD,List.getElem?_zipWith,
    List.getElem?_eq_getElem (by omega : index s < f.length),
    List.getElem?_eq_getElem (by omega : index s < g.length),Option.getD_some]

theorem assemble (hf : f₀.length=2^n) (hg : g₀.length=2^n)
    (hu : Convolution n f₀ g₀ u) (hv : Convolution n f₁ g₀ v) (hw : Convolution n f₀ g₁ w) :
    Convolution (n+1) (f₀++f₁) (g₀++g₁) (u ++ v.zipWith min w) := by
  apply of_optimal
  · simp only [List.length_append,List.length_zipWith,hu.1,hv.1,hw.1,Nat.min_self,Nat.pow_succ]
    omega
  rintro (_ | ⟨x,s⟩) hs
  · simp at hs
  have h := Nat.succ.inj hs
  cases x
  · obtain ⟨⟨a,c,hc,he⟩,hl⟩ := at_length hu h
    refine ⟨⟨_,_,.outside hc,?_⟩,?_⟩
    · rwa [low hu.1 _ h,low hf _ (hc.len.1.trans h),low hg _ (hc.len.2.trans h)]
    intro a c e
    cases e with
    | outside e =>
      rw [low hu.1 _ h,low hf _ (e.len.1.trans h),low hg _ (e.len.2.trans h)]
      exact hl _ _ e
  · obtain ⟨⟨a,c,hc,he⟩,hl⟩ := at_length hv h
    obtain ⟨⟨a',c',hc',he'⟩,hl'⟩ := at_length hw h
    unfold optimal
    rw [high hu.1 _ h,paired hv.1 hw.1 h]
    constructor
    · rw [Int.min_def]
      split
      · refine ⟨_,_,.left hc,?_⟩
        rwa [high hf _ (hc.len.1.trans h),low hg _ (hc.len.2.trans h)]
      · refine ⟨_,_,.right hc',?_⟩
        rwa [low hf _ (hc'.len.1.trans h),high hg _ (hc'.len.2.trans h)]
    intro a c e
    cases e with
    | left e =>
      rw [high hf _ (e.len.1.trans h),low hg _ (e.len.2.trans h)]
      exact Int.le_trans (Int.min_le_left ..) (hl _ _ e)
    | right e =>
      rw [low hf _ (e.len.1.trans h),high hg _ (e.len.2.trans h)]
      exact Int.le_trans (Int.min_le_right ..) (hl' _ _ e)

end Halves
end MSSC
