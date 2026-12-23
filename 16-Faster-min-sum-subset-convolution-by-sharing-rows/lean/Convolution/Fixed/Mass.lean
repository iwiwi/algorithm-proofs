module

public import Convolution.Equality.Wrap

@[expose] public section
set_option autoImplicit false

/-!
The phase score can be computed without any joins. Reindex the two
mixtures by donor and suffix split. Each record has multiplicity one
per address, including addresses with identical displacements.
-/

namespace MSSC.Frame

def term (a : Frame) (L : Nat) (W : Weights) (v : Mask) (u p : Pair) :=
  if keepLeft a.q.plan.A a.q.plan.B (imageL (a.D v) p) && broad a.q.plan.B p then a.passed L W p (flip (a.D v) p) (cup u.1 u.2) u else 0

def portion (a : Frame) (L : Nat) (W : Weights) (v : Mask) :=
  mass a.suffixes (fun u => mass (rows a.m) (a.term L W v u))

def score (a : Frame) (L : Nat) (W : Weights) :=
  mass (cube a.t) (a.portion L W)

def activeTerm (a : Frame) (L : Nat) (W : Weights) (v : Mask) (u p : Pair) :=
  if flip (a.D v) p = p then 0 else a.term L W v u p

def moving (a : Frame) (L : Nat) (W : Weights) :=
  mass (others a.t) fun v =>
    mass a.suffixes fun u => mass (rows a.m) (a.activeTerm L W v u)

def staticTerm (a : Frame) (L : Nat) (v : Mask) (u p : Pair) :=
  if flip (a.D v) p = p then a.term L [] v u p else 0

def stationary (a : Frame) (L : Nat) :=
  mass (others a.t) fun v =>
    mass a.suffixes fun u => mass (rows a.m) (a.staticTerm L v u)

def weightSum (a : Frame) (L : Nat) (W : Weights) (off : Int) :=
  total (a.q.domain a.k) ((a.probe L W 0 0 off).mixture a.code [])

variable {a : Frame} {L : Nat} {W : Weights}

theorem masked_total (b : Bool) (s : List Pair) (f : Pair → Int) :
    (if b then total s f else 0) =
      total s (fun u => if b then f u else 0) := by cases b <;> simp

theorem shifted_sum (hw : a.amplitude L W) (v : Mask) :
    (a.portion L W v : Int) =
      total (a.q.domain a.k) ((a.probe L W 0 0 0).shifted [] (a.D v)) +
      total (a.q.domain a.k) ((a.probe L W 0 0 (-(L:Int))).shifted [] (a.D v)) := by
  rw [portion,mass_as_total,suffixes,chosen,total_filter,parts,total_flatMap,← total_add,
    show a.q.domain a.k =
      (cross (rows a.m) (layer a.d a.k)).filter (eligible a.q.plan.A a.q.plan.B) from rfl,total_filter,total_cross]
  conv => rhs; rw [total_swap]
  apply total_congr
  intro s hs
  rw [← total_perm (flip_perm (a.dim v)),total_map]
  simp only [Probe.shifted,← total_add,eligible,masked_total]
  conv => rhs; rw [total_swap]
  apply total_congr
  intro u hu
  rw [mass_as_total,masked_total]
  apply total_congr
  intro p hp
  rw [flip_twice (a.dim v) hp,
    item_pair hw hp (flip_mem (a.dim v) hp) rfl (mem_layer.mp hs).1 hu]
  simp [term, (cut_of_mem hu).union_eq,keepLeft,imageL,receiverUnion,broad]
  grind

theorem score_eq (hw : a.amplitude L W) :
    (a.score L W : Int) = a.weightSum L W 0 + a.weightSum L W (-(L:Int)) := by
  rw [score,mass_as_total]
  simp only [shifted_sum hw,total_add]
  unfold weightSum Probe.mixture
  rw [total_swap (cube a.t) (a.q.domain a.k),total_swap (cube a.t) (a.q.domain a.k)]
  rfl

theorem term_le (a : Frame) (L : Nat) (W : Weights) (v : Mask) (u p : Pair) :
    a.term L W v u p ≤ 1 := by unfold term passed hit; split <;> first | decide | (split <;> decide)

theorem portion_le (a : Frame) (L : Nat) (W : Weights) (v : Mask) :
    a.portion L W v ≤ a.suffixes.length * 3^a.m := by
  apply mass_bound
  intro u _
  simpa using mass_bound (xs := rows a.m) (f := a.term L W v u)
    (fun p _ => term_le ..)

theorem score_le (a : Frame) (L : Nat) (W : Weights) :
    a.score L W ≤ 2^a.t * (3^a.d * 3^a.m) := by
  apply Nat.le_trans (mass_bound fun v _ => portion_le ..)
  rw [length_cube]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans (chosen_le ..) (parts_le ..)))

def weight (a : Frame) := a.q.plan.bias.moveFactors.weight a.q.plan.A a.q.plan.B a.q.plan.C
def volume (a : Frame) := volumeSum a.q.plan.bias.moveFactors a.t a.code * a.suffixes.length

theorem weight_pos (a : Frame) : 0 < a.weight :=
  let e := a.q.plan.move_pos
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos e.1) (Nat.pow_pos e.2.1)) (Nat.pow_pos e.2.2)

theorem moving_le (a : Frame) (L : Nat) (W : Weights) :
    a.moving L W * a.weight ≤ a.volume := by
  rw [moving,volume,volumeSum,← mass_mul_right,← mass_mul_right]
  apply mass_le
  intro v _
  rw [← mass_mul_right,Nat.mul_comm _ a.suffixes.length]
  apply mass_bound
  intro u _
  rw [← mass_mul_right,← bothTotal a.q.plan.bias,shift_length,a.len]
  apply mass_le
  intro p hp
  by_cases h : (keepLeft a.q.plan.A a.q.plan.B (imageL (a.D v) p) && broad a.q.plan.B p) = true
  · change _ ≤ bothWeight a.q.plan.bias (a.D v) p
    rw [bothAt a.q.plan (a.dim v) hp h]
    apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul a.weight))
    apply Nat.mul_le_mul_right
    unfold activeTerm
    split
    · decide
    · exact term_le ..
  · simp [activeTerm,term,h]

theorem stationary_le (a : Frame) (L : Nat) :
    a.stationary L ≤ a.suffixes.length * fixedSum a.m a.t a.code := by
  rw [stationary,fixedSum,← mass_mul_left]
  apply mass_le
  intro v _
  apply mass_bound
  intro u _
  change _ ≤ 3^(a.m-pop (a.D v))
  rw [← fixed_count (a.dim v)]
  apply mass_le
  intro p _
  unfold staticTerm hit
  split
  · exact term_le ..
  · exact Nat.le_refl _

theorem split_term (a : Frame) (L : Nat) (W : Weights) (v : Mask) (u p : Pair) :
    a.term L W v u p = a.activeTerm L W v u p + a.staticTerm L v u p := by
  unfold activeTerm staticTerm
  split
  · rename_i h
    simp only [term,passed,h,accepts,Int.add_sub_cancel,Nat.zero_add]
  · simp

theorem split_portion (a : Frame) (L : Nat) (W : Weights) :
    mass (others a.t) (a.portion L W) = a.moving L W + a.stationary L := by
  unfold portion moving stationary
  rw [← mass_add]
  apply mass_congr
  intro v _
  rw [← mass_add]
  apply mass_congr
  intro u _
  rw [← mass_add]
  exact mass_congr fun p _ => split_term a L W v u p

theorem zero_portion (a : Frame) (L : Nat) (W : Weights) :
    a.portion L W (zeros a.t) = a.portion L [] (zeros a.t) := by
  apply mass_congr
  intro u _
  apply mass_congr
  intro p hp
  simp only [term,passed,D,shift_zero,a.len,flip_zero hp,accepts,Int.add_sub_cancel]

theorem score_split (a : Frame) (L : Nat) (W : Weights) :
    a.score L W = a.portion L [] (zeros a.t) + (a.moving L W + a.stationary L) := by
  rw [score,mass_others,zero_portion,split_portion]

theorem single_cost (hw : a.amplitude L W) (r t : Nat) {off : Int}
    (he : off = 0 ∨ off = -(L:Int)) :
    mass (others a.t) (fun v => (a.probe L W r t off).matchesCost (a.D v)) ≤
      a.moving L W + a.stationary L := by
  rw [← split_portion]
  apply mass_le
  intro v _
  apply mass_le
  intro u hu
  obtain ⟨hs,hc⟩ := mem_parts.mp (chosen_parts hu)
  rw [Probe.hits,a.dim]
  apply mass_le
  intro p hp
  unfold Probe.passes term
  rw [← pass_pair hw hp (flip_mem (a.dim v) hp) rfl (mem_layer.mp hs).1 hc.mem r t]
  change (if keepLeft a.q.plan.A a.q.plan.B (imageL (a.D v) p) && broad a.q.plan.B p then _ else _) ≤ _
  split
  · rcases he with rfl|rfl
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  · exact Nat.zero_le _

end MSSC.Frame
