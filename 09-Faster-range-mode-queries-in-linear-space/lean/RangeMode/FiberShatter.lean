module

public import RangeMode.FiberPanel

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Panel

theorem prescribe {p : Panel} {x : Bag} (hx : x.Nodup) (hb : ∀ a ∈ x, a < p.q)
    (hl : x.length < 2^(p.l+1)) {v : Data} (hw : p.valid v) :
    ∃ m, p.valid m ∧ ∀ a ∈ x, p.get m a = v a := by
  suffices ∀ u : Nat, ∀ y : Bag, y.Nodup → (∀ a ∈ y, a < p.q) →
      y.length ≤ u → y.length < 2^(p.l+1) →
      ∃ m, p.valid m ∧ ∀ a ∈ y, p.get m a = v a from
    this x.length x hx hb (Nat.le_refl _) hl
  intro u
  induction u with
  | zero =>
    intro y _ _ hn _
    have hy : y = [] := by simpa using hn
    exact ⟨v,hw,by simp [hy]⟩
  | succ u ih =>
    intro y hy he hn hl
    by_cases hem : y = []
    · exact ⟨v,hw,by simp [hem]⟩
    obtain ⟨a,ha,I,hI,hi,hs⟩ := isolate (k := p.k) (t := p.t) hy he hem hl
    obtain ⟨j,hj,hc,hj'⟩ := p.fiber _ (he _ ha) I hI hi
    have hu := List.length_erase_of_mem ha
    obtain ⟨m,hm,hv⟩ := ih (y.erase a) (hy.erase _)
      (fun b h => he _ (List.erase_sublist.subset h)) (by omega) (by omega)
    obtain ⟨z,hz,hf⟩ := reach_digit (hw a) (p.value m a) (m j) (p.C a j) hc
    refine ⟨put m j z,fun r => by simp only [put]; split; exact hz; exact hm _,?_⟩
    intro b h
    by_cases hag : b = a
    · subst b
      rw [get,value,update _ _ hj]; exact hf
    have hh : p.C b j = 0 :=
      Classical.byContradiction (fun hd => hag (hs b h (hj' b (he b h) hd)).symm)
    rw [get,value,update _ _ hj,hh,Int.zero_mul,Int.add_zero]
    exact hv b ((List.mem_erase_of_ne hag).mpr h)

end Panel

structure Lookup (p : Panel) where
  S : Nat
  left : Data
  right : Data
  store : Data → Data
  answer : Nat → Nat → Nat → Nat
  fl : ∀ i < p.q, left i < S
  fr : ∀ i < p.q, right i < S
  fw : ∀ m, p.valid m → p.valid (store m)
  ok : ∀ m, p.valid m → ∀ i < p.q, answer i (store m (left i)) (store m (right i)) = p.get m i

end RangeMode.Fiber
