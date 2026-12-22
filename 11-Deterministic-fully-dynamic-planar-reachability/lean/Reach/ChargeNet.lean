module
public import Reach.BatchOverhead

@[expose] public section

/-! A single indexed scan bound from the input triples to the
next signed certificate. It includes all four marked sweeps on
the double cover and sparse emission of signed links. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush Assembly
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat} {R : List Record} {L : Pieces}

def meter (c : Frame Nat) (l : List Arc) (base : Nat) :=
  reads c l false + reads c l true +
  probes c (instructions c l) base (layout c (field c l)) +
  20*((raw c l).length + tries (raw c l)) +
  10*(inventory (dataList (instructions c l))).length + 10*inputSize c l

def sizeUnit (c : Frame Nat) (l : List Arc) := levels c * inputSize c l
def unit (c : Frame Nat) (l : List Arc) := levels c * sizeUnit c l

theorem visitsSmall (c l) : visitsAt (total c) ≤ 49*sizeUnit c l := by
  have pos : 0 < levels c := Nat.succ_pos _
  have q : total c ≤ inputSize c l := by unfold inputSize; omega
  have e : total c ≤ sizeUnit c l := Nat.le_trans q (Nat.le_mul_of_pos_left _ pos)
  have v : 8*(total c).log2+16 ≤ 16*levels c := by unfold levels; omega
  have z := Nat.mul_le_mul v (Nat.mul_le_mul_left 3 q)
  rw [show 16*levels c*(3*inputSize c l) = 48*sizeUnit c l by
    unfold sizeUnit; rw [show 48 = 16*3 by decide]; ac_rfl] at z
  unfold visitsAt; omega

theorem normalRead (g : Drawn c T E) (h : Cert E (graph l) T) (u) :
    reads c l u ≤ 1792 * sizeUnit c l := by
  have a : heightRate c ≤ 16*levels c := by unfold heightRate levels; omega
  apply Nat.le_trans (read_bound g h u)
  apply Nat.le_trans (Nat.mul_le_mul_right _ a)
  unfold sizeUnit
  exact Nat.le_of_eq (by rw [show 1792 = 16*112 by decide]; ac_rfl)

theorem normalProbes (g : Drawn c T E) (h : Cert E (graph l) T) (a d) :
    probes c (instructions c l) a d ≤ 4753 * unit c l := by
  have a' : 40+57*levels c ≤ 97*levels c := by unfold levels; omega
  apply Nat.le_trans (probing g h _ _)
  apply Nat.le_trans (Nat.mul_le_mul a' (visitsSmall c l))
  unfold unit
  exact Nat.le_of_eq (by rw [show 4753 = 97*49 by decide]; ac_rfl)

theorem scan (g : Drawn c T E) (h : Cert E (graph l) T) (a : Nat) :
    meter c l a ≤ 12000 * unit c l := by
  have r := normalRead g h false
  have s := normalRead g h true
  have t := normalProbes g h a (layout c (field c l))
  have w := visitsSmall c l
  have p := pre_cost g h
  have v := available g h
  have z : 0 < levels c := Nat.succ_pos _
  have x : total c+1 ≤ inputSize c l := by unfold inputSize; omega
  have y : inputSize c l ≤ sizeUnit c l := Nat.le_mul_of_pos_left _ z
  have j : sizeUnit c l ≤ unit c l := Nat.le_mul_of_pos_left _ z
  unfold meter; omega

theorem compress_bound (g : Drawn c T E) (h : Cert E (graph l) T)
    (f : ∀ x, T x → x < a) :
    let A := compress c l a
    A.length ≤ budget (total c) ∧ limited T a (total c) A ∧ Cert E (graph A) T ∧
    meter c l a ≤ 12000*((total c).log2+1)^2*(l.length+total c+1) := by
  obtain ⟨z,p,q⟩ := certified g h f
  exact ⟨z,p,q,Nat.le_trans (scan g h a) (Nat.le_of_eq (by
    unfold unit sizeUnit levels inputSize; rw [Nat.pow_two]; ac_rfl))⟩

end Reach.Code
