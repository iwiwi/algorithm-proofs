module

public import Convolution.Reserve.Bound
public import Convolution.Witness.Program

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- Linear scans before and after the independent passes. In the middle
the magnitude bound is enlarged from b to n+b bits. -/
def pipeline (p : Program) (r : Schedule) (q : Program) (fuel n b : Nat) (f g : List Int) :
    Option Datum := do
  let data ← execute fuel p (arrays n b f g)
  let h ← repeatPass r fuel n (n+b) (decodeList data.snd.snd.fst) (decodeList data.snd.snd.snd)
    (passes n) (ceilingArray n (n+b))
  execute fuel q (.pair (.num n) (array h))

/-- Both conversion programs pay their full cumulative allocations.
The overhead covers the external arrays, decoding and control. -/
def Pipeline (p : Program) (r : Schedule) (q : Program) (n b : Nat) (f g : List Int)
    (out : Datum) (t s : Nat) :=
  ∃ (a c z : List Int) (i j u v : Nat),
    BlockFits n (n+b) a ∧ BlockFits n (n+b) c ∧ BlockFits n (n+b+1) z ∧
    Time p (arrays n b f g) (arrays n (n+b) a c) i ∧
    Space p (arrays n b f g) (arrays n (n+b) a c) (32*i) ∧
    Passes r n (n+b) a c (passes n) (ceilingArray n (n+b)) z u v ∧
    Time q (.pair (.num n) (array z)) out j ∧ Space q (.pair (.num n) (array z)) out (32*j) ∧
    overhead n (n+b)+i+u+j ≤ t ∧ overhead n (n+b)+32*i+v+32*j ≤ s

namespace Pipeline
variable {p q : Program} {r : Schedule} {n b t s : Nat} {f g : List Int} {out : Datum}

theorem evaluates (h : Pipeline p r q n b f g out t s) (fuel : Nat) (hf : fuel ≥ t) :
    pipeline p r q fuel n b f g = some out := by
  obtain ⟨a,c,z,i,j,u,v,_,_,_,hi,_,hu,hj,_,ht,_⟩ := h
  have he := hi.computes (b := fuel) (by omega)
  have hg := hu.evaluates fuel (by omega)
  have hw := hj.computes (b := fuel) (by omega)
  simp only [pipeline,he]
  simp [arrays,Datum.snd,Datum.fst,decode_array,hg,hw]

theorem unique {t' s' : Nat} {y : Datum}
    (h : Pipeline p r q n b f g out t s) (g' : Pipeline p r q n b f g y t' s') : out = y :=
  Option.some.inj ((h.evaluates _ (Nat.le_max_left _ _)).symm.trans
    (g'.evaluates _ (Nat.le_max_right _ _)))

theorem time_cube (n : Nat) : 2^n ≤ passRate n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

def weight (a c d z : Nat) :=
  128*(z+z+2)^3+64*(z+2)^a+(z+z+2)^c+64*(z+2)^d

theorem poly (a c d : Nat) : Poly (fun z => z) (weight a c d) := by
  have k := Poly.base (fun z : Nat => z)
  have h := k.add (.const 2)
  have w := (k.add k).add (.const 2)
  exact ((((Poly.const 128).mul (w.pow 3)).add ((Poly.const 64).mul
    (h.pow a))).add (w.pow c)).add ((Poly.const 64).mul (h.pow d))

theorem charge {i j l t : Nat} (a c d : Nat) (hl : 2^n ≤ l)
    (hi : i = (n+b+2)^a*(2^n+1)) (hj : j = (n+b+2)^d*(2^n+1))
    (ht : t ≤ (n+(n+b)+2)^c*l) :
    overhead n (n+b)+32*i+t+32*j ≤ weight a c d (n+b)*l := by
  have hh : n+(n+b)+2 ≤ n+b+(n+b)+2 := by omega
  have ha : 2^n+1 ≤ 2*l := by have : 0 < 2^n := Nat.pow_pos (by decide); omega
  rw [weight,Nat.add_mul,Nat.add_mul,Nat.add_mul,overhead,Nat.mul_right_comm 128]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)) hl
      · rw [hi,show 64=32*2 by decide]
        apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
        exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _))
  · rw [hj,show 64=32*2 by decide]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    exact Nat.le_of_eq (by ac_rfl)

end Pipeline

open Witness in
theorem batched_witness_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t s : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Pipeline Start.prepare.program Reserve.program Finish.recover.program
        n b f g (.pair (array h) (array w)) t s ∧
      t ≤ (n+b+2)^e*(passRate n+1) ∧ s ≤ (n+b+2)^e*2^n ∧
      (∀ fuel ≥ t, pipeline Start.prepare.program Reserve.program Finish.recover.program
        fuel n b f g = some (.pair (array h) (array w))) ∧
      ∀ y t' s', Pipeline Start.prepare.program Reserve.program Finish.recover.program
        n b f g y t' s' → y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Start.runs
  obtain ⟨c,hc⟩ := batched_correct
  obtain ⟨d,hd⟩ := Finish.runs
  obtain ⟨e,he⟩ := Pipeline.poly a c d
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  have hf' := left_fits (show BlockFits n b f from ⟨hf,fu⟩)
  have hg' := right_fits (show BlockFits n b g from ⟨hg,gu⟩)
  obtain ⟨z,t,s,hz,hr,ht,hs,_⟩ := hc n (n+b) _ _ hf'.1 hg'.1 hf'.2 hg'.2
  obtain ⟨hval,hidx⟩ := decode hf hg hz
  have hi := ha n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  have hj := hd n b z (hz.fits hf' hg')
  have hq : Pipeline Start.prepare.program Reserve.program Finish.recover.program
      n b f g (.pair (array (high n z)) (array (low n z)))
      ((n+b+2)^e*(passRate n+1)) ((n+b+2)^e*2^n) := by
    refine ⟨_,_,_,_,_,_,_,hf',hg',hz.fits hf' hg',hi,hi.space,hr,hj,hj.space,?_,?_⟩
    · have h := Pipeline.charge (n := n) (b := b) a c d
        (Nat.le_trans (Pipeline.time_cube n) (Nat.le_succ _)) rfl rfl ht
      exact Nat.le_trans (by omega) (Nat.le_trans h (Nat.mul_le_mul_right _ (he (n+b))))
    · exact Nat.le_trans (Pipeline.charge a c d (Nat.le_refl _) rfl rfl hs)
        (Nat.mul_le_mul_right _ (he (n+b)))
  exact ⟨_,_,_,_,hval,hidx,hq,Nat.le_refl _,Nat.le_refl _,hq.evaluates,
    fun _ _ _ h => h.unique hq⟩

end MSSC
