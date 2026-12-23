module

public import Convolution.Cover.Counts
public import Convolution.Select.Work

@[expose] public section
set_option autoImplicit false

/-!
A block has three color counts and three prescribed intersections.
For one block, choose the mask that leaves the fewest rows uncovered.
The proof uses averages over all masks of the prescribed size.
-/

namespace MSSC

structure Block where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat

namespace Block
variable (t : Block)

def n := t.a+t.b+t.c
def d := t.x+t.y+t.z
def freq := binom t.a t.x * binom t.b t.y * binom t.c t.z
def count := binom t.n t.d
def period := t.count/t.freq+1
def copies := (2*t.n+1)*t.period

def shape (r : Pair) := decide (pop r.1=t.a) && decide (pop r.2=t.b)
def targets := (rows t.n).filter t.shape
def accepts (D : Mask) (r : Pair) :=
  decide (pop (meet D r.1)=t.x) && decide (pop (meet D r.2)=t.y)

def remain (U : List Pair) (D : Mask) := U.filter fun r => !(t.accepts D r)
def penalty (U : List Pair) (D : Mask) := (t.remain U D).length
def pick (U : List Pair) := select (layer t.n t.d) [] (t.penalty U)
def missed (U : List Pair) := t.remain U (t.pick U)

theorem freq_le : t.freq ≤ t.count :=
  Nat.le_trans (Nat.mul_le_mul_right _ (binom_join ..)) (binom_join ..)

theorem period_pos : 0 < t.period := Nat.succ_pos _
theorem copies_pos : 0 < t.copies := Nat.mul_pos (Nat.succ_pos _) t.period_pos

theorem mem_targets {r : Pair} :
    r ∈ t.targets ↔ r ∈ rows t.n ∧ pop r.1=t.a ∧ pop r.2=t.b := by
  simp [targets,shape]

theorem frequency {r : Pair} (h : r ∈ t.targets) :
    mass (layer t.n t.d) (fun D => if t.accepts D r then 1 else 0) = t.freq := by
  obtain ⟨hr,ha,hb⟩ := t.mem_targets.mp h
  obtain ⟨hl,hc⟩ := mem_rows.mp hr
  have he : (cup r.1 r.2).length-pop (cup r.1 r.2)=t.c := by
    rw [hl,← hc.ranks,ha,hb,n,Nat.add_sub_cancel_left]
  have hv := triple_count hc t.x t.y t.z
  rw [ha,hb,he,hl] at hv
  rw [layer,mass_filter]
  apply Eq.trans _ hv
  apply mass_congr
  intro D hD
  have hg := meet_diff_pop ((mem_cube.mp hD).trans hl.symm)
  rw [← meet_cut hc] at hg
  by_cases hx : pop (meet D r.1)=t.x <;> by_cases hy : pop (meet D r.2)=t.y
  · have eq : pop D=t.d ↔ pop (diff D (cup r.1 r.2))=t.z := by unfold d; omega
    simp [rankHit,hit,accepts,hx,hy,eq]
  all_goals simp [rankHit,hit,accepts,hx,hy]

theorem average {U : List Pair} (hu : U ⊆ t.targets) :
    mass (layer t.n t.d) (t.penalty U) + U.length*t.freq = U.length*t.count := by
  have he : t.penalty U = fun D => mass U (fun r => if t.accepts D r then 0 else 1) := by
    funext D
    rw [penalty,remain,← Nat.mul_one (List.length _),← mass_const,mass_filter]
    apply mass_congr
    intro r _
    cases e : t.accepts D r <;> simp
  rw [he,mass_swap,← mass_const,← mass_add,← mass_const]
  apply mass_congr
  intro r hr
  rw [← t.frequency (hu hr),← mass_add]
  apply Eq.trans _ (show mass (layer t.n t.d) (fun _ => 1) = t.count from
    (mass_const ..).trans (Nat.mul_one _))
  apply mass_congr
  intro D _
  split <;> rfl

theorem pick_mem (ht : 0 < t.freq) (U : List Pair) : t.pick U ∈ layer t.n t.d :=
  (select_spec (Nat.lt_of_lt_of_le ht t.freq_le) [] (t.penalty U)).1

theorem pick_good (U : List Pair) (hu : U ⊆ t.targets) :
    U.length * t.freq ≤ (U.length-(t.missed U).length)*t.count := by
  have hm := select_mean (l := layer t.n t.d) [] (t.penalty U)
  change t.count*(t.missed U).length ≤ _ at hm
  have he := t.average hu
  rw [Nat.sub_mul,Nat.mul_comm (t.missed U).length]
  omega

end Block
end MSSC
