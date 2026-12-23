module

public import Convolution.Equality.Core

@[expose] public section
set_option autoImplicit false

/-!
Two cyclic reads implement divisibility by an arbitrary positive modulus L.
The arguments are reduced to [0,L) before convolution. If the ambient cyclic
length is at least 2L, the only relevant differences are 0 and L. We also
fold additive prefix phases into the three residue tables.
-/

namespace MSSC

theorem two_reads {M L : Nat} (hl : 0 < L) (hm : 2*L ≤ M) (x y z : Int) :
    let d := x % (L:Int) + y % (L:Int) - z % (L:Int)
    hit (d % (M:Int) = 0) + hit ((d + -(L:Int)) % (M:Int) = 0) =
      hit ((L:Int) ∣ x+y-z) := by
  let d := x % (L:Int) + y % (L:Int) - z % (L:Int)
  have hi : 0 < (L:Int) := by omega
  have h : -(L:Int) < d ∧ d < 2*(L:Int) := by
    have := Int.emod_nonneg x (Int.ne_of_gt hi)
    have := Int.emod_nonneg y (Int.ne_of_gt hi)
    have := Int.emod_nonneg z (Int.ne_of_gt hi)
    have := Int.emod_lt_of_pos x hi
    have := Int.emod_lt_of_pos y hi
    have := Int.emod_lt_of_pos z hi
    unfold d; omega
  have zero (a : Int) (h : a.natAbs < M) : a % (M:Int) = 0 ↔ a = 0 :=
    ⟨fun he => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Int.dvd_iff_emod_eq_zero.mpr he) h,fun he => by simp [he]⟩
  have he : (x+y-z) % (L:Int) = d % (L:Int) := by
    rw [Int.sub_emod,Int.add_emod,Int.emod_sub_emod]
  have hv : (L:Int) ∣ x+y-z ↔ d = 0 ∨ d = (L:Int) := by
    rw [Int.dvd_iff_emod_eq_zero,he,← Int.dvd_iff_emod_eq_zero]
    constructor
    · intro hd
      by_cases hr : d < (L:Int)
      · exact .inl (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
      · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
          (Int.dvd_sub hd (Int.dvd_refl _)) (by omega)
        omega
    · rintro (hd|hd) <;> simp [hd]
  change hit (d % (M:Int) = 0) + hit ((d + -(L:Int)) % (M:Int) = 0) = _
  simp only [hit,hv,zero d (by omega),zero (d + -(L:Int)) (by omega)]
  split <;> split <;> split <;> omega

theorem phase_prefix (W : Weights) (a b : Mask) (h : a.length = W.length) :
    phase W (a++b) = phase W a := by
  induction W generalizing a with
  | nil => simp [phase]
  | cons z w ih =>
    cases a with
    | nil => simp at h
    | cons x a => simp [ih a (by simpa using h)]

theorem Cut.phase_sum {a b s : Mask} (h : Cut a b s) (W : Weights) :
    phase W s = phase W a + phase W b := by
  induction h generalizing W with
  | nil => simp [phase]
  | outside _ ih | left _ ih | right _ ih =>
    cases W with
    | nil => simp [phase]
    | cons z w => simp [ih] <;> omega

namespace Frame

def raw (a : Frame) (p r : Pair) (s : Mask) (u : Pair) :=
  a.q.X (p.1 ++ u.1) + a.q.Y (p.2 ++ u.2) - a.q.Z (cup r.1 r.2 ++ s)

def passed (a : Frame) (L : Nat) (W : Weights) (p r : Pair) (s : Mask) (u : Pair) :=
  hit (accepts L W p.1 r.1 (a.raw p r s u))

variable {a : Frame} {p r u : Pair} {s : Mask} {W : Weights} {L : Nat}

theorem keys_valid (hp : p ∈ rows a.m) (hr : r ∈ rows a.m)
    (hs : s.length = a.d) (hu : u ∈ splits s) :
    p.1 ++ u.1 ∈ cube a.q.n ∧ p.2 ++ u.2 ∈ cube a.q.n ∧ cup r.1 r.2 ++ s ∈ cube a.q.n := by
  have he := (cut_of_mem hu).len
  have hl := row_lengths hp
  simp only [mem_cube,List.length_append,he.1,he.2,hs,hl.1,hl.2,(mem_rows.mp hr).1,
    lengthSum,and_self]

theorem pass_pair (hw : a.amplitude L W) (hp : p ∈ rows a.m) (hr : r ∈ rows a.m)
    (hb : p.2 = r.2) (hs : s.length = a.d) (hu : u ∈ splits s) (j k : Nat) :
    hit ((a.probe L W j k 0).matchesAt [] p r s u) +
    hit ((a.probe L W j k (-(L:Int))).matchesAt [] p r s u) = a.passed L W p r s u := by
  obtain ⟨hx,hy,hz⟩ := keys_valid hp hr hs hu
  have ha := (row_lengths hp).1.trans hw.2.symm
  have hb' := (row_lengths hp).2.trans hw.2.symm
  have hc := (mem_rows.mp hr).1.trans hw.2.symm
  have he : a.raw p r s u + phase W p.1 - phase W r.1 =
      (a.q.X (p.1 ++ u.1) + phase W p.1) +
      (a.q.Y (p.2 ++ u.2) + phase W p.2) -
      (a.q.Z (cup r.1 r.2 ++ s) + phase W (cup r.1 r.2)) := by
    rw [raw,(mem_rows.mp hr).2.phase_sum,hb]; omega
  have h0 (v : Mask) : phase [] v = 0 := rfl
  simp only [Probe.matchesAt,Probe.score,Probe.modulus,probe,keyed,support_on _ hx,
    support_on _ hy,support_on _ hz,h0,phase_prefix W _ _ ha,phase_prefix W _ _ hb',
    phase_prefix W _ _ hc,Int.add_zero,Int.sub_zero,passed,accepts,he]
  exact two_reads hw.1.1 hw.1.2 _ _ _

theorem item_pair (hw : a.amplitude L W) (hp : p ∈ rows a.m) (hr : r ∈ rows a.m)
    (hb : p.2 = r.2) (hs : s.length = a.d) (hu : u ∈ splits s) (j k : Nat) :
    (a.probe L W j k 0).item [] p r s u + (a.probe L W j k (-(L:Int))).item [] p r s u =
      if pop p.1 = a.q.plan.A ∧ pop u.1 = a.q.plan.x then
        (a.passed L W p r s u : Int) *
          ((a.q.X (p.1++u.1))^j * (a.q.Y (p.2++u.2))^k) else 0 := by
  obtain ⟨hx,hy,_⟩ := keys_valid hp hr hs hu
  rw [← pass_pair hw hp hr hb hs hu j k,Int.natCast_add,Int.add_mul,Probe.item,Probe.item]
  have hw' (off : Int) : (a.probe L W j k off).weight p u =
      if pop p.1 = a.q.plan.A ∧ pop u.1 = a.q.plan.x then
        (a.q.X (p.1++u.1))^j * (a.q.Y (p.2++u.2))^k else 0 := by
    by_cases hi : pop p.1 = a.q.plan.A <;> by_cases hj : pop u.1 = a.q.plan.x <;>
      simp [Probe.weight,Probe.coeff,hi,hj,probe,powerTable,support_on _ hx,support_on _ hy]
  rw [hw',hw']
  simp only [hit]
  by_cases hv : pop p.1 = a.q.plan.A ∧ pop u.1 = a.q.plan.x <;> simp only [hv,true_and,↓reduceIte] <;>
    split <;> split <;> simp

theorem probe_pair (hw : a.amplitude L W) (j k : Nat) {z : Cell} (hz : z ∈ a.q.domain a.k) :
    (a.probe L W j k 0).result z + (a.probe L W j k (-(L:Int))).result z =
      a.q.moment L j k z := by
  have h (off : Int) : (a.probe L W j k off).result z =
      (a.probe L W j k off).shifted [] (zeros a.m) z := by
    exact (support_on _ (show z ∈ (a.probe L W j k off).required from hz)).trans
      (Probe.zero_term (j := a.probe L W j k off) [] (List.mem_filter.mp hz).1).symm
  obtain ⟨hp,hs,_⟩ := mem_cells.mp (List.mem_filter.mp hz).1
  change z.1 ∈ rows a.m at hp
  rw [h,h,Probe.shifted,Probe.shifted,flip_zero hp,← total_add]
  have hr := (List.mem_filter.mp hz).2
  simp only [eligible,broad,Bool.and_eq_true,decide_eq_true_eq] at hr
  have hv := (mem_rows.mp hp).2.ranks
  have ha : pop z.1.1 = a.q.plan.A := by omega
  rw [Chart.moment,cuts,total_filter]
  apply total_congr
  intro u hu
  rw [item_pair hw hp hp rfl hs hu]
  by_cases h : pop u.1 = a.q.plan.x
  · simp only [ha,h,and_self,↓reduceIte,decide_true,passed,accepts,Int.add_sub_cancel,hit,Chart.test]
    change ((if (L:Int) ∣ a.q.residual z u then 1 else 0 : Nat) : Int) *
      (a.q.x z u ^ j * a.q.y z u ^ k) = _
    split <;> simp
  · simp [h]

end Frame
end MSSC
