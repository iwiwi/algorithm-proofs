module

public import RangeMode.PackedRanks

@[expose] public section

namespace RangeMode.Packed.Plan
open Probe Bucket Digits

def rhs (z : Plan) (P : Prefixes) (p k g u : Nat) :=
  z.quot P p k g + (u : Int) - 2

def tag (z : Plan) (P : Prefixes) (p k g u : Nat) :=
  z.label (z.quot P p k) (z.rhs P p k g u)

def rounded (z : Plan) (P : Prefixes) (p k i j : Nat) :=
  decide (z.tag P p k (z.macroOf i) 2 ≤ z.tag P p k (z.macroOf j) (z.pick P p k i j))

def keep (z : Plan) (P : Prefixes) (p k i j : Nat) :=
  !z.good P i j k || z.rounded P p k i j

def noise (z : Plan) (P : Prefixes) (p k i j : Nat) :=
  z.rounded P p k i j &&
    decide (z.rhs P p k (z.macroOf j) (z.pick P p k i j) < z.quot P p k (z.macroOf i))

theorem rating_shift {z : Plan} {P : Prefixes} {i j p k : Nat}
    (h : z.Counts P) (hp : p < z.D) (hk : k < z.D)
    (hu : z.good P i j p = true) (hv : z.good P i j k = true) :
    z.rating P i j p < z.rating P i j k ↔
    z.quot P p k (z.macroOf i) ≤ z.rhs P p k (z.macroOf j) (z.pick P p k i j) := by
  have hp' := rating_eq h hp hu
  have hk' := rating_eq h hk hv
  obtain ⟨hp1,hp2⟩ := of_decide_eq_true hu
  obtain ⟨hk1,hk2⟩ := of_decide_eq_true hv
  rw [rhs,pick,← shift (rem_lt (p := p) hk1) (rem_lt (p := p) hk2),
    rem_eq h hp hk hp1 hk1,rem_eq h hp hk hp2 hk2]
  omega

theorem same_label (z : Plan) (P : Prefixes) (p k g : Nat) :
    z.tag P p k g 2 = z.label (z.quot P p k) (z.quot P p k g) := by
  simp [tag,rhs]

theorem keep_wins {z : Plan} {P : Prefixes} {i j p k : Nat}
    (h : z.Counts P) (hp : p < z.D) (hk : k < z.D)
    (hu : z.good P i j p = true) (hi : i ≤ j)
    (hw : score P i j p < score P i j k) : z.keep P p k i j = true := by
  cases hv : z.good P i j k with
  | false => simp [keep,hv]
  | true =>
    have he : z.rating P i j p < z.rating P i j k := by
      rw [legal_rating h hp hu hi,legal_rating h hk hv hi]; omega
    have hh := z.label_mono (x := z.quot P p k) ((rating_shift h hp hk hu hv).mp he)
    rw [keep,hv,Bool.not_true,Bool.false_or]
    rw [rounded,same_label]; exact decide_eq_true hh

theorem keep_charge {z : Plan} {P : Prefixes} {i j p k : Nat}
    (h : z.Counts P) (hp : p < z.D) (hk : k < z.D)
    (hu : z.good P i j p = true) :
    bit (z.keep P p k i j) ≤ bit (!z.good P i j k) +
      bit (decide (z.rating P i j p < z.rating P i j k)) + bit (z.noise P p k i j) := by
  cases hv : z.good P i j k with
  | false =>
    have := bit_le (z.keep P p k i j)
    rw [show bit (!false) = 1 from rfl]; omega
  | true =>
    cases ew : decide (z.rating P i j p < z.rating P i j k) with
    | true =>
      have := bit_le (z.keep P p k i j)
      rw [show bit true = 1 from rfl]; omega
    | false =>
      have he := of_decide_eq_false ew
      rw [rating_shift h hp hk hu hv] at he
      have hg := Int.lt_of_not_ge he
      simp [keep,hv,noise,hg]

theorem error_quot {z : Plan} {P : Prefixes} {i j p k : Nat} (hi : i < z.Q)
    (hn : z.noise P p k i j = true) :
    rank (order z.G (z.quot P p k)) (z.macroOf i) / z.e =
      z.tag P p k (z.macroOf j) (z.pick P p k i j) := by
  simp only [noise,rounded,same_label,Bool.and_eq_true,decide_eq_true_eq] at hn
  exact label_error (macro_lt hi) hn.1 hn.2

theorem error_bound (z : Plan) (P : Prefixes) (p k j : Nat) :
    total z.Q (fun i => bit (z.noise P p k i j)) ≤ 4*z.e*z.W := by
  let x := order z.G (z.quot P p k)
  let l := fun i => rank x (z.macroOf i)
  let key := fun i => pair z.W (pair z.e (z.pick P p k i j) (l i%z.e)) (i%z.W)
  have hl (i : Nat) := Nat.mod_lt (l i) z.ep
  have hi (i : Nat) := Nat.mod_lt i z.wp
  apply Mix.injective_count (key := key)
  · exact fun i _ => pair_lt (pair_lt (z.index_lt _ _) (hl i)) (hi i)
  intro i hic v hvc ha hb he
  obtain ⟨e1,e2⟩ := Mix.join_eq (hi i) (hi v) he
  obtain ⟨e3,e4⟩ := Mix.join_eq (hl i) (hl v) e1
  have ht : l i / z.e = l v / z.e := by
    unfold l x
    rw [error_quot hic ha,error_quot hvc hb,e3]
  have he' : l i = l v := by
    have h1 := Nat.div_add_mod (l i) z.e
    rw [ht,e4,Nat.div_add_mod] at h1
    exact h1.symm
  have hix : z.macroOf i ∈ x := by simpa [x,order] using macro_lt hic
  have hvx : z.macroOf v ∈ x := by simpa [x,order] using macro_lt hvc
  have hu := (rank_spec hix).2
  change x[l i]? = _ at hu
  rw [he'] at hu
  have hquot : i/z.W = v/z.W := Option.some.inj (hu.symm.trans (rank_spec hvx).2)
  have hx := Nat.div_add_mod i z.W
  rw [hquot,e2,Nat.div_add_mod] at hx
  exact hx.symm

end RangeMode.Packed.Plan
