module

public import RangeMode.FiberBits

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

theorem halves (x : Bag) (f : Nat → Bool) :
    (x.filter f).length+(x.filter (fun b => !(f b))).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases h : f a <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false,List.length_cons] <;> omega

def Same (k : Nat) (I : Bag) (a b : Nat) :=
  ∀ i ∈ I, lane k a i = lane k b i

theorem isolate {k t l : Nat} {x : Bag} (hx : x.Nodup) (h : ∀ a ∈ x, a < k^t)
    (hn : x ≠ []) (hl : x.length < 2^(l+1)) :
    ∃ a ∈ x, ∃ I : Bag, I.length ≤ l ∧ (∀ i ∈ I, i < t) ∧ ∀ b ∈ x, Same k I a b → a = b := by
  induction l generalizing x with
  | zero =>
    have hm : x.length=1 := by have := List.length_pos_iff.mpr hn; omega
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hm
    exact ⟨a,by simp,[],Nat.le_refl _,by simp,by simp⟩
  | succ l ih =>
    match x with
    | [] => contradiction
    | [a] => exact ⟨a,by simp,[],Nat.zero_le _,by simp,by simp⟩
    | a::b::xs =>
      let x := a::b::xs
      have hi : ∃ i < t, lane k a i ≠ lane k b i := by
        apply Classical.byContradiction; intro hf
        have he := digit_ext (h a (by simp)) (h b (by simp)) (fun i hi =>
          Classical.byContradiction (fun hu => hf ⟨i,hi,hu⟩))
        exact (List.nodup_cons.mp hx).1 (by simp [he])
      obtain ⟨i,hi,he⟩ := hi
      let f : Nat → Bool := fun u => decide (lane k a i = lane k u i)
      have hs (g : Nat → Bool) (hg : ∀ u v, lane k u i = lane k v i → g u = g v)
          (h₀ : x.filter g ≠ []) (h₁ : (x.filter g).length < 2^(l+1)) :
          ∃ c ∈ x, ∃ I : Bag, I.length ≤ l+1 ∧ (∀ j ∈ I, j < t) ∧ ∀ d ∈ x, Same k I c d → c = d := by
        obtain ⟨c,hc,I,hI,hm,hu⟩ := ih (List.Nodup.sublist List.filter_sublist hx)
          (fun _ hv => h _ (List.mem_filter.mp hv).1) h₀ h₁
        obtain ⟨hc',hc''⟩ := List.mem_filter.mp hc
        refine ⟨c,hc',i::I,Nat.succ_le_succ hI,?_,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact hi
          · exact hm _ hj
        · intro d hd hv
          apply hu
          · exact List.mem_filter.mpr ⟨hd,(hg c d (hv i (by simp))).symm.trans hc''⟩
          · exact fun j hj => hv j (by simp [hj])
      rw [Nat.pow_succ] at hl
      by_cases hl' : (x.filter f).length < 2^(l+1)
      · exact hs f (fun _ _ ht => by simp only [f,ht]) (List.ne_nil_of_mem
          (show a ∈ x.filter f by simp [x,f])) hl'
      · have hh := halves x f
        change x.length < _ at hl
        exact hs (fun u => !(f u)) (fun _ _ ht => by simp only [f,ht]) (List.ne_nil_of_mem
          (show b ∈ x.filter (fun u => !(f u)) by simp [x,f,he])) (by omega)

end RangeMode.Fiber
