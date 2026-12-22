module

public import Interval.Bulk
public import Interval.Partition

@[expose] public section

/-!
Three simultaneous views of a balanced spatial partition, indexed by
their actual greedy transitions. One update can read two older maps
(full and sparse) and the full map of the updated base. The desired
new view limits the number of instructions.
-/
namespace Interval.Retention

inductive View
  | prior
  | base
  | current

abbrev Pools := View → Pool
abbrev Weights := View → Nat

def outputs (b : Nat) (p : Pool) :=
  if high p then (terminals p b).length else 0

def risk (a : Nat) (t : Weights) : Weights := fun v => mass (a*t v)
def allViews (x : Weights) := x .prior + x .base + x .current

/-- The constants allow 7 old and fresh boundary splits and four
straddles per witness, plus one instruction. The source bound allows
two complete runs and four sparse runs per old terminal, two per
base terminal and one final blank in each tree. -/
inductive Apply (a : Nat) (t : Weights) : (cost : Nat) → Prop
  | skip : Apply a t 0
  | patch {k r w : Nat} :
      Bulk k r w → k ≤ 16*min a (t .current) →
      r ≤ 3+6*(t .prior+t .base) → Apply a t w

variable {a b m n k r w : Nat} {x : Weights} {s : Pools}

theorem scaled_source {y : Nat} (jobs : k ≤ 16*a) :
    mass (6*(k*y)) ≤ 10*(mass (a*y)+1) := by
  have u : 1*mass (6*(k*y)) ≤ 10*(mass (a*y)+1) := by
    apply scale_ratio
    rw [Nat.mul_one,Nat.one_mul,← Nat.mul_assoc 6,← Nat.mul_assoc (10*10)]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem Apply.cost {t : Weights} (h : Apply a t w) :
    w ≤ 512*allViews (risk a t) := by
  cases h with
  | skip => exact Nat.zero_le _
  | @patch k r w alg jobs runs =>
    have p := alg.positive
    have u : k ≤ 16*a := by omega
    have v : k*r ≤ 3*(k*k)+6*(k*t .prior)+6*(k*t .base) := by
      have le := Nat.le_trans runs (show
          3+6*(t .prior+t .base) ≤ 3*k + 6*t .prior + 6*t .base by omega)
      apply Nat.le_trans (Nat.mul_le_mul_left k le)
      exact Nat.le_of_eq (by grind)
    have reg : mass (3*(k*k)) ≤ 512*k := by
      apply mass_le
      rw [Nat.mul_mul_mul_comm 512,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    have y := scaled_source (y := t .prior) u
    have z := scaled_source (y := t .base) u
    have sum := Nat.le_trans (mono v) (sum_near _ _)
    have q := sum_near (3*(k*k)) (6*(k*t .prior))
    have cap := scale_min a (t .current)
    have bound := alg.bound
    unfold allViews risk
    omega

def mergePools (l r : Pools) : Pools := fun v => l v ++ r v
def weightJoin (a : Nat) (x y t : Weights) : Weights :=
  fun v => x v + y v + risk a t v

/-- A common event partition. An absent or low map is interpreted
as all tags. Subtrees ignored by the update can use skip throughout. -/
inductive PatchTree : (leaves load bound : Nat) → Pools → Weights → (cost : Nat) → Prop
  | tip {m a b : Nat} {p : Pools} :
      (∀ v, ¬high (p v) ∧ (p v).length ≤ m) →
      PatchTree m a b p (fun _ => 0) 0
  | node {m n a c b d i j w : Nat} {l r : Pools} {x y : Weights} :
      PatchTree m a b l x i → PatchTree n c d r y j →
      (∀ v, Sorted (l v ++ r v) ∧ Starts b (l v ++ r v) ∧ Ends d (l v)) →
      b ≤ d → 4*m ≤ 3*(m+n) → 4*n ≤ 3*(m+n) →
      Apply (a+c) (fun v => outputs b (l v ++ r v)) w →
      PatchTree (m+n) (a+c) b (mergePools l r)
        (weightJoin (a+c) x y (fun v => outputs b (l v ++ r v))) (i+j+w)

theorem PatchTree.projection (h : PatchTree m a b s x w) (v : View) :
    (∃ k, Partition m a b (s v) (x v) k) ∧ (¬high (s v) → x v = 0) := by
  induction h with
  | tip le => exact ⟨⟨0,.stop (le v).1 (le v).2⟩,fun _ => rfl⟩
  | @node m n a c b d i j w l r x y _ _ facts le bl br _ il ir =>
    obtain ⟨⟨k,tl⟩,cl⟩ := il
    obtain ⟨⟨q,tr⟩,cr⟩ := ir
    obtain ⟨o,u,z⟩ := facts v
    simp only [mergePools, weightJoin, risk, outputs]
    by_cases hh : high (l v ++ r v)
    · rw [ite_eq_left hh]
      exact ⟨⟨_,.branch tl tr o u z le hh bl br⟩,fun no => False.elim (no hh)⟩
    · obtain ⟨ll,rr⟩ := low_children o hh
      rw [ite_eq_right hh,cl ll,cr rr,Nat.mul_zero,show mass 0 = 0 from rfl]
      exact ⟨⟨0,.stop hh (by rw [List.length_append]; exact Nat.add_le_add tl.size tr.size)⟩,
        fun _ => rfl⟩

theorem PatchTree.charge (h : PatchTree m a b s x w) : w ≤ 512*allViews x := by
  induction h with
  | tip _ => exact Nat.zero_le _
  | node _ _ _ _ _ _ step il ir =>
    have q := step.cost
    unfold allViews weightJoin at *
    omega

end Interval.Retention
