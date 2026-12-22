module

public import RangeMode.Stage
public import RangeMode.Magnitude

@[expose] public section

/-! Scalar operation accounting for the suffix tables. A static axis
is implemented by a coefficient array, including its zero entries. -/
namespace RangeMode.Tensor
open Thin Digits

def coeff (l : Axis) (i j : Nat) := l.op (spike j) i

def dense (l : Axis) : Axis :=
  ⟨l.src,l.dst,fun x i => dot l.src x (coeff l i)⟩

theorem dense_eq {l : Axis} (h : OK l) {i : Nat} (hi : i < l.dst) (x : VectorI) :
    (dense l).op x i = l.op x i :=
  (linear_dot (h.2.2 i hi) x).symm

theorem dense_dims (ls : List Axis) :
    src (ls.map dense) = src ls ∧ dst (ls.map dense) = dst ls := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons l ls ih =>
    rw [List.map_cons,src,src,dst,dst,ih.1,ih.2]; exact ⟨rfl,rfl⟩

theorem run_dense {ls : List Axis} (h : Good ls) (x : VectorI) :
    Agrees (dst ls) (run (ls.map dense) x) (run ls x) := by
  induction ls generalizing x with
  | nil => exact fun _ _ => rfl
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := good_cons.mp h
    intro z hz
    have hp := (good_sizes ht).2
    have hi : z / dst ls < l.dst := (Nat.div_lt_iff_lt_mul hp).mpr hz
    simp only [List.map_cons,run,(dense_dims ls).1,(dense_dims ls).2]
    rw [dense_eq hl hi]
    exact (hl.2.2 _ hi).1 _ _ (fun i _ => ih ht _ _ (Nat.mod_lt z hp))

def Narrow (p : Nat) (ls : List Axis) :=
  ∀ l ∈ ls, l.dst ≤ l.src ∧ l.src ≤ p

theorem narrow_cons {p : Nat} {l : Axis} {ls : List Axis} :
    Narrow p (l :: ls) ↔ (l.dst ≤ l.src ∧ l.src ≤ p) ∧ Narrow p ls := by
  simp [Narrow]

theorem narrow_out {p : Nat} {ls : List Axis} (h : Narrow p ls) : dst ls ≤ src ls := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := narrow_cons.mp h
    exact Nat.mul_le_mul hl.1 (ih ht)

/-- Store all l.src tail vectors once, then for every output do a
    length-l.src dot product, with counters, offsets and writes included. -/
def scalar : List Axis → Nat
  | [] => 8
  | l :: ls => l.src * scalar ls + 64 * (l.src+1) * dst (l :: ls)

theorem scalar_bound {p : Nat} {ls : List Axis} (h : Narrow p ls) :
    scalar ls ≤ (8 + 64*(p+1)*ls.length) * src ls := by
  induction ls with
  | nil => simp [scalar,src]
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := narrow_cons.mp h
    rw [scalar]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih ht))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.succ_le_succ hl.2)) (narrow_out h)))
    rw [src,List.length_cons,Nat.mul_succ (64*(p+1))]
    exact Nat.le_of_eq (by grind)

def evaluate (ls : List Axis) (x : VectorI) : Work VectorI :=
  ⟨run (ls.map dense) x, scalar ls⟩

/-- Bound the magnitude of entries, including products and partial sums,
    by the product of per-axis bounds. -/
def FitsInt (n B : Nat) (x : VectorI) := ∀ i < n, (x i).natAbs ≤ B
def CoeffBound (B : Nat) (ls : List Axis) := ∀ l ∈ ls, Bounded (coeff l) l.dst l.src B

theorem partial_bound {l : Axis} {B C : Nat} {x : VectorI} {i t : Nat}
    (hc : Bounded (coeff l) l.dst l.src C) (hx : FitsInt l.src B x) (hi : i < l.dst)
    (ht : t ≤ l.src) :
    (dot t x (coeff l i)).natAbs ≤ l.src * (B*C) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ ht)
  apply sum_bound
  intro j hj
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hx j (by omega)) (hc i hi j (by omega))

theorem run_magnitude {p B C : Nat} {ls : List Axis} {x : VectorI}
    (h : Good ls) (hn : Narrow p ls) (hc : CoeffBound C ls) (hx : FitsInt (src ls) B x) :
    FitsInt (dst ls) ((p*C)^ls.length * B) ((evaluate ls x).val) := by
  induction ls generalizing x with
  | nil => simpa [evaluate,List.map,src,dst,run] using hx
  | cons l ls ih =>
    obtain ⟨hl,ht⟩ := good_cons.mp h
    obtain ⟨hl',ht'⟩ := narrow_cons.mp hn
    have ht'' : CoeffBound C ls := fun a ha => hc a (by simp [ha])
    intro z hz
    have hp := (good_sizes ht).2
    have hi : z / dst ls < l.dst := (Nat.div_lt_iff_lt_mul hp).mpr hz
    simp only [evaluate,List.map_cons,run,(dense_dims ls).1,(dense_dims ls).2]
    let y : VectorI := fun i => (evaluate ls (view x (i*src ls))).val (z % dst ls)
    have hinput : FitsInt l.src ((p*C)^ls.length * B) y := by
      intro i hi'
      exact ih ht ht' ht'' (x := view x (i*src ls))
        (fun _ hj => hx _ (pair_lt hi' hj)) _ (Nat.mod_lt _ hp)
    apply Nat.le_trans (partial_bound (hc l (by simp)) hinput hi (Nat.le_refl _))
    apply Nat.le_trans (Nat.mul_le_mul_right _ hl'.2)
    rw [List.length_cons,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

/-- Forming mixed-radix addresses uses the precomputed suffix strides
    and one indexed local address map per axis. -/
def gatherCost (ss : List Stage) (readCost : Nat) :=
  (readCost + 64*(ss.length+1)) * src (post ss)

def readAndRun (ss : List Stage) (readCost : Nat) (m : Mem) : Work VectorI :=
  Work.charge (gatherCost ss readCost) (evaluate (post ss) (gather ss m))

theorem readAndRun_eq {ss : List Stage} {m x : Mem} (h : Sound ss)
    (hm : Agrees (dst (prep ss)) m (run (prep ss) x)) (a : Nat) :
    Agrees (dst (goal ss)) (readAndRun ss a m).val (run (goal ss) x) := by
  have he := run_dense (sound_parts h).2.1 (gather ss m)
  rw [(sound_dims h).2] at he
  exact fun i hi => (he i hi).trans (decode_stage h hm i hi)

theorem readAndRun_time {ss : List Stage} {p : Nat} (hn : Narrow p (post ss))
    (m : Mem) (a : Nat) :
    (readAndRun ss a m).time ≤ (a + 64*(ss.length+1) + 8 + 64*(p+1)*ss.length) *
      src (post ss) := by
  simp only [readAndRun,evaluate,Work.charge,gatherCost]
  apply Nat.le_trans (Nat.add_le_add_left (scalar_bound hn) _)
  exact Nat.le_of_eq (by simp only [post,List.length_map]; grind)

end RangeMode.Tensor
