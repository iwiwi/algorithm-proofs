module

public import Interval.CensusTrail

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Storage (after entry Banks valid Shift Pathway)

variable {x y : Config τ .finished} {b c : Banks τ} {t h d : Nat}

/-- Bank occupancy indexed by the same instruction number as the
host trail. The complete cold bank stays charged until delivery. -/
structure Series (b : Banks τ) (x : Config τ .finished) (c : Banks τ)
    (t : Nat) (bs : Nat → Banks τ) : Prop where
  first : bs 0 = b
  last : bs t = c
  coherent : ∀ i, i ≤ t → valid (bs i) (after x i)
  motion : ∀ i, i < t → Shift (bs i) .finished (bs (i+1))

theorem chain (p : Pathway b x c y t h d) :
    ∃ bs, Series b x c t bs := by
  induction p with
  | @one b c _ _ _ before mv done =>
    refine ⟨fun i => if i = 0 then b else c,rfl,rfl,?_,?_⟩
    · intro i le
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact before
      · exact done
    · intro i lt
      have : i = 0 := by omega
      subst i
      exact mv
  | @append b c e x y z n h d m g f r s il ir =>
    obtain ⟨u,a,j,p,q⟩ := il
    obtain ⟨v,k,l,w,o⟩ := ir
    let bs := fun i => if i < n then u i else v (i-n)
    have low (i : Nat) (le : i ≤ n) : bs i = u i := by
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · simp [bs,k,j]
      · simp [bs,lt]
    have high (i : Nat) (le : n ≤ i) : bs i = v (i-n) := by
      simp [bs,Nat.not_lt.mpr le]
    refine ⟨bs,(low _ (Nat.zero_le _)).trans a,?_,?_,?_⟩
    · rw [high _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,l]
    · intro i le
      by_cases lt : i < n
      · rw [low i (by omega)]; exact p i (by omega)
      · rw [high i (by omega),show after x i = after y (i-n) from by
          conv => lhs; arg 2; rw [show i = n+(i-n) by omega]
          rw [Storage.after_add,r.endAt]]
        exact w _ (by omega)
    · intro i lt
      by_cases early : i < n
      · rw [low i (by omega),low (i+1) early]
        exact q i early
      · rw [high i (by omega),high (i+1) (by omega),show i+1-n = i-n+1 by omega]
        exact o _ (by omega)

theorem Series.size {bs : Nat → Banks τ} (r : Series b x c t bs)
    {i : Nat} (le : i ≤ t) : b.count ≤ (bs i).count ∧ (bs i).count ≤ c.count := by
  have sorted (j k : Nat) (u : j ≤ k) (v : k ≤ t) : (bs j).count ≤ (bs k).count := by
    induction u with
    | refl => exact Nat.le_refl _
    | step h ih => exact Nat.le_trans (ih (by omega)) (r.motion _ v).size.1
  exact ⟨r.first ▸ sorted 0 i (Nat.zero_le _) le, r.last ▸ sorted i t le (Nat.le_refl _)⟩

theorem overlap {v : Done τ} (p : Pathway b x c (.halt v) t h d)
    {i : Nat} (lt : i < t) : scratch (after x i) + Scratch.reserve (after x i) ≤ h+4 := by
  have peak (j : Nat) (le : j ≤ t) : scratch (after x j) ≤ h := by
    rcases Nat.eq_or_lt_of_le le with rfl|strict
    · rw [p.endAt,(Scratch.end_size v).1]; omega
    · obtain ⟨_,_,_,_,ok⟩ := p.inside strict
      exact ok
  have old := peak i (Nat.le_of_lt lt)
  have new := peak (i+1) lt
  have size := (Scratch.equation (after x i)).2.1
  rw [after] at new
  omega

end Census
end Engine
end Interval.Live
