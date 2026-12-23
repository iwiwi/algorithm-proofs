module

public import Convolution.Ultra.Witness

@[expose] public section
set_option autoImplicit false

/-! Precision separated from an additive exponential cost, for the
same signed-array program as on the wide branch of the joint bound. -/

namespace MSSC.Ultra

open Wide Witness

theorem arbitrary :
    ∃ c e, ∀ (n b : Nat) (f g : List Int),
      BlockFits n b f → BlockFits n b g →
    ∃ h : List Int, Convolution n f g h ∧
      Time program.program (arrays n b f g) (array h)
        ((n+2)^e*(scanBudget n (b+2^(c*n))+1)) := by
  obtain ⟨c,e,he⟩ := singly
  refine ⟨c,e,?_⟩
  intro n b f g hf hg
  obtain ⟨p,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf.1 hg.1 hf.2 hg.2
  obtain ⟨_,hv,hr⟩ := he p p.memory p.stored
  rw [ints_exact hv] at hr
  exact ⟨_,p.correct.lists,hr⟩

theorem every :
    ∃ k e, ∀ (n b : Nat) (f g : List Int), BlockFits n b f → BlockFits n b g →
    ∃ (h w : List Int) (a : Nat), Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time packed (arrays n b f g) (.pair (array h) (array w)) a ∧
      a ≤ (n+2)^e*((b+2^(k*n)+1)*2^n) := by
  obtain ⟨a,ha⟩ := Wide.starts
  obtain ⟨k,c,hc⟩ := arbitrary
  obtain ⟨d,hd⟩ := Wide.finishes
  obtain ⟨e,he⟩ := spending a c d
  refine ⟨k,e,?_⟩
  intro n b f g hf hg
  have hf' := left_fits hf
  have hg' := right_fits hg
  obtain ⟨z,hz,hm⟩ := hc n (n+b) _ _ hf' hg'
  rw [Nat.add_assoc n b] at hm
  obtain ⟨hval,hidx⟩ := decode hf.1 hg.1 hz
  have hv := budget_mono (n:=n) (Nat.le_add_right b (2^(k*n)))
  have hr := (ha n b f g hf hg).weaken (Nat.mul_le_mul_left _ hv)
  have hs := (hd n b z (hz.fits hf' hg')).weaken (Nat.mul_le_mul_left _ hv)
  have hn : Time (.atom .fst) (arrays n (n+b) (left n f) (right n g)) (.num n) 2 :=
    .atom .fst (Nat.le_refl _)
  have hq := Run.pair hn hm (Nat.le_refl _)
  have h := Run.seq (Run.seq hr hq (Nat.le_refl _)) hs (Nat.le_refl _)
  exact ⟨_,_,_,hval,hidx,h,he n (b+2^(k*n))⟩

theorem all_cost (d : Nat) :
    ∃ e, ∀ n b k t : Nat, t ≤ (n+2)^d*((b+2^(k*n)+1)*2^n) →
      32*t + 2*2^n*(n+b+2) ≤ (n+2)^e*(2^n*(b+1)+2^((k+1)*n)) := by
  let x : Nat → Nat := fun n => n
  have m := ((Poly.base x).add (.const 2))
  obtain ⟨e,he⟩ := ((Poly.const 32).mul (m.pow d)).add ((Poly.const 2).mul m)
  refine ⟨e,?_⟩
  intro n b k t ht
  have hi : n+b+2 ≤ (n+2)*(b+2^(k*n)+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    have := Nat.zero_le (2^(k*n))
    omega
  have a := Nat.mul_le_mul_left (2*2^n) hi
  have u : 2^n*(b+1)+2^((k+1)*n) = (b+2^(k*n)+1)*2^n := by
    rw [Nat.add_mul k,Nat.one_mul,Nat.pow_add,Nat.mul_comm (2^n) (b+1),← Nat.add_mul]
    rw [Nat.add_right_comm b]
  rw [u]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (he n))
  rw [Nat.add_mul,Nat.mul_assoc 32]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ ht)
  exact Nat.le_trans a (Nat.le_of_eq (by unfold x; ac_rfl))

end MSSC.Ultra

namespace MSSC

theorem additive_correct :
    ∃ c e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time Ultra.packed (arrays n b f g) (.pair (array h) (array w)) a ∧
      Space Ultra.packed (arrays n b f g) (.pair (array h) (array w)) (32*a) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*(2^n*(b+1)+2^(c*n)) ∧
      (∀ fuel ≥ a, execute fuel Ultra.packed (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y t, Time Ultra.packed (arrays n b f g) y t → y = .pair (array h) (array w) := by
  obtain ⟨k,d,hd⟩ := Ultra.every
  obtain ⟨e,he⟩ := Ultra.all_cost d
  refine ⟨k+1,e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨h,w,a,hc,hw,ht,hb⟩ := hd n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  exact ⟨_,_,_,hc,hw,ht,ht.space,he n b k a hb,
    fun _ hi => ht.computes hi,fun _ _ h' => h'.unique ht⟩

end MSSC
