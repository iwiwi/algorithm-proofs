module

public import Convolution.Trade.Wrap

@[expose] public section
set_option autoImplicit false

namespace MSSC.Trade
open Witness

theorem correct :
    ∃ e : Nat,
    ∀ (m n b : Nat) (f g : List Int), m ≤ n → f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Tuned Wide.prepare.program program Wide.recover.program m n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+2)^e*((b+1)*(3^(n-m)*(280873500^m/100000000^m+1))) ∧
      s ≤ (n+2)^e*((b+1)*(2^n+(257998900^m/100000000^m+1))) ∧
      (m = 2243*n/3067 →
        t ≤ (n+2)^e*((b+1)*(285889000^n/100000000^n+1)) ∧
        s ≤ (n+2)^e*((b+1)*2^n)) ∧
      (∀ fuel ≥ t, tuned Wide.prepare.program program Wide.recover.program fuel m n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Tuned Wide.prepare.program program Wide.recover.program m n b f g y t' s' → y = .pair (array h) (array w) := by
  obtain ⟨i,hi⟩ := Wide.starts
  obtain ⟨e,he⟩ := solved
  obtain ⟨j,hj⟩ := Wide.finishes
  obtain ⟨k,hk⟩ := poly i e j
  refine ⟨k,?_⟩
  intro m n b f g hm hf hg fu gu
  have hf' := left_fits (show BlockFits n b f from ⟨hf,fu⟩)
  have hg' := right_fits (show BlockFits n b g from ⟨hg,gu⟩)
  have hn := Nat.add_sub_of_le hm
  obtain ⟨z,t,s,hz,hr,ht,hs⟩ := he m n (n-m) (n+b) (left n f) (right n g)
    (Nat.le_of_eq hn) (by rw [hn]; exact hf') (by rw [hn]; exact hg')
  rw [hn] at hz
  obtain ⟨hval,hidx⟩ := decode hf hg hz
  have ha := hi n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  have hc := hj n b z (hz.fits hf' hg')
  have hl := Halves.whole_large (Nat.le_succ_of_le (cube_le_rate m)) (n-m)
  rw [hn] at hl
  have wt := account i e j hl ht
  have ws := account i e j (Nat.le_add_right ..) hs
  have hq : Tuned Wide.prepare.program program Wide.recover.program m n b f g
      (.pair (array (high n z)) (array (low n z)))
      (weight i e j n*((b+1)*(3^(n-m)*(rate m+1))))
      (weight i e j n*((b+1)*(2^n+(peak m+1)))) := by
    exact ⟨_,_,_,_,_,_,_,hf',hg',hz.fits hf' hg',ha,ha.space,hr,hc,hc.space,Nat.le_trans (by omega) wt,ws⟩
  refine ⟨_,_,_,_,hval,hidx,hq,wrap (hk n) (Nat.le_mul_of_pos_left _ (by decide)),
    wrap (hk n) (Nat.le_mul_of_pos_left _ (by decide)),?_,hq.evaluates,fun _ _ _ h => h.unique hq⟩
  intro hcut
  refine ⟨wrap (hk n) (time_bound hcut hn),wrap (hk n) ?_⟩
  have hp : peak m ≤ 2^n := by rw [hcut]; exact kept_space _
  have : 0 < 2^n := Nat.pow_pos (by decide)
  omega

end MSSC.Trade
