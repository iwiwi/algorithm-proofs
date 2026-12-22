module
public import Reach.SmallBatch

@[expose] public section

/-! Compiling all diagonal records. This variant reruns earlier sweeps to bound the live state independently of the emitted rows. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

variable {t : I → Task} {k : I → Nat} {H : I → Rel Nat}

theorem make_page (q : Quick Γ t) (h : Access Γ pos) (g : Quick Γ n)
    (f : ∀ i, Family (Real (H i) (pos i) (n i))) (r : ∀ i, Correct (n i) (H i) (pos i) (t i))
    (x : Quick Γ k) (s : TinyCost Γ k) :
    Makes Γ (fun i => page (n i) (pos i) (t i) (k i)) (fun i => weight (t i)) := by
  apply (make_tasks q h g f r x s).join
  intro J Δ π p u
  have d j := live (f (π j)) (r (π j)) (k (π j))
  exact (make_prints u (pos:=fun i => pos (π i)) (h.get p) (p.get g)
    (fun j y m => ((d j).clean y m).1.1)).slow
      (((tinyConst Δ 2).times _).weaken (by intro j; have := (d j).load; omega))

theorem make_paper (q : Quick Γ t) (h : Access Γ pos) (g : Quick Γ n)
    (f : ∀ i, Family (Real (H i) (pos i) (n i))) (r : ∀ i, Correct (n i) (H i) (pos i) (t i)) :
    Makes Γ (fun i => paper (n i) (pos i) (t i) (Bracket.depth (n i))) (fun i => weight (t i)) := by
  have s := Bracket.tiny_depth g.bound
  apply Makes.slow (a:=fun i => 6*weight (t i)) _ ((tinyConst Γ 6).multiplied _)
  apply (s.range (Bracket.quick_depth g)).collect (f:=fun i => page (n i) (pos i) (t i))
  · intro J Δ π k p m x
    have u : TinyCost Δ k := (Bracket.tiny_depth (p.small g.bound)).ofLe
      (fun j => Nat.le_of_lt (List.mem_range.mp (m j)))
    exact (make_page (p.get q) (pos:=fun j => pos (π j)) (h.get p) (p.get g)
      (H:=fun j => H (π j)) (fun _ => f _) (fun _ => r _) x u).relax (fun i => Nat.le_mul_of_pos_left _ (by decide : 0<6))
  intro i j _
  exact Nat.le_trans (tally_length need _) (Nat.le_trans (page_bound (f i) (r i) j)
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

theorem make_diagonal (q : Quick Γ l) (h : Access Γ pos) (g : Quick Γ n)
    (f : ∀ i, Family (Real (present (l i)) (pos i) (n i))) :
    Makes Γ (fun i => diagonal (n i) (pos i) (l i)) (fun i => (l i).length + n i) := by
  apply (g.range.relax (b:=fun i => (l i).length + n i) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p y
  exact (make_paper ((p.get q).pair y) (pos:=fun j => pos (π j)) (h.get p) (p.get g)
    (H:=fun j => present (l (π j))) (fun _ => f _) (fun _ => origin ..)).relax (by intro; simp [weight])

theorem diagonal_small (g : Quick Γ n) (f : ∀ i, Family (Real (present (l i)) (pos i) (n i))) :
    Soft Γ (fun i => tally need (diagonal (n i) (pos i) (l i))) n :=
  ((Bracket.tiny_depth g.bound).multiplied (fun i => 6*n i)).chain
    ((tinyConst Γ 6).multiplied n) |>.weaken (fun i => diagonal_cost (f i))

end Reach.Sweeps
