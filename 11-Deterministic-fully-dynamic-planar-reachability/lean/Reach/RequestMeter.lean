module
public import Reach.PortFees

@[expose] public section

/-! Sum the actual requests over the same two loops as install.
Each attempt examines at most two ranges. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush Assembly
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat} {R : List Record} {L : Pieces}

theorem listSum {A : Type} (q : List A) (f : A → Nat) (N : Nat)
    (u : ∀ x, x ∈ q → f x ≤ N) : (q.map f).sum ≤ N*q.length := by
  induction q with
  | nil => simp
  | cons v q ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have := ih fun x e => u _ (.tail _ e)
    have := u v (.head _)
    omega

theorem price_attempt (g : Drawn c T E) (h : Cert E (graph l) T)
    (a d x) (i : Fin (dataList (instructions c l)).length) :
    attempt c (dataList (instructions c l)) a d x i ≤ 40+57*levels c := by
  let R := instructions c l
  let L := dataList R
  have q : dataList R = slices c l := copies c l
  have f : Fine c T (L.get i) :=
    (filter_plan (plan g h)).slices _ (by change L.get i ∈ slices c l; rw [← show L = _ from q]; exact List.get_mem _ _)
  have width : Contours.depth (L.get i) ≤ levels c := depth_le f
  have n : ((L.get i).bands x).length ≤ 2 := by
    rw [matchesList]
    exact atMostTwo _ (corresponding_in _ _) _
  have w := listSum ((L.get i).bands x) (bandCost c L a d x i)
    (17+26*Contours.depth (L.get i)) (fun _ _ => band_cost _ _ _ _ _ _ _)
  have bound := Nat.le_trans w (Nat.mul_le_mul_left _ n)
  change attempt c L a d x i ≤ _
  dsimp only [attempt]
  omega

def costsAt (c : Frame Nat) (r : List Record) (a : Nat) (d : Publish.Layout Nat)
    (i : Fin (dataList r).length) :=
  ((activeRows r i).map (fun x => attempt c (dataList r) a d x i)).sum

def probes (c : Frame Nat) (r : List Record) (a : Nat) (d : Publish.Layout Nat) :=
  ((List.finRange (dataList r).length).map (costsAt c r a d)).sum

theorem probing (g : Drawn c T E) (h : Cert E (graph l) T) (a d) :
    probes c (instructions c l) a d ≤ (40+57*levels c)*visitsAt (total c) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (attempt_bound g h))
  rw [← charges]
  apply weighted_sum
  intro i _
  exact listSum _ _ _ (fun x _ => price_attempt g h a d x i)

end Reach.Code
