module
public import Reach.RailRepair

@[expose] public section

/-! Evaluating the explicit-card and child sections of a plan on a single group. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}

theorem make_strips (s : Quick Γ N) (m : Quick Γ M) (a : Quick Γ b) (q : Quick Γ R) :
    Makes Γ (fun i => strips (N i) (M i) (b i) (R i)) (fun i => (R i).length) := by
  apply q.flatThin (op:=fun i => pieces (N i) (M i) (b i))
  intro J Δ π t p _ y
  have z := Alg.empty Δ (X:=Bay.Row)
  have w := (fast_match (p.get s) y).both (fast_match (p.get m) y).neg
  exact ⟨(p.get a).ifTrue ((fast_leave y).cons ((fast_return y).cons z))
      (w.ifTrue ((fast_cross y (flag _ true)).cons z) z),
    (tinyConst _ 2).ofLe (by intro j; simp only [pieces]; split; simp; split <;> simp)⟩

theorem strip_bound (N M b R) : (strips N M b R).length ≤ 2*R.length :=
  Contours.flat_bound _ _ _ (by intro; intro; unfold pieces; split; simp; split <;> simp)

theorem size_soft (K : Nat) {n : I → Nat} {C : I → Nat} (h : ∀ i, C i ≤ K*n i) :
    Soft Γ C n := ((tinyConst _ K).multiplied n).weaken h

theorem slice_charge (Γ : Env I) (N : I → Tree Nat) (R : I → Foil.Sheet) :
    Soft Γ (fun i => (slice (N i) (R i)).length) (fun i => (R i).length) :=
  size_soft _ (fun _ => Nat.le_of_eq (size_slice ..))

theorem make_piece_cards (s : Quick Γ N) (m : Quick Γ M) (a : Quick Γ b) (q : Quick Γ R)
    (z : Quick Γ (fun i => Bay.gear (slice (N i) (R i))))
    (u : ∀ i, Bay.Usable (slice (N i) (R i))) :
    Makes Γ (fun i => (strips (N i) (M i) (b i) (R i)).map (Weld.card (slice (N i) (R i))))
      (fun i => (R i).length) := by
  apply (make_strips s m a q).join
  intro J Δ π p t
  exact (Weld.build_cards t (S:=fun j => slice (N (π j)) (R (π j))) (p.get z)
    (fun _ => u _)).slow (size_soft 2 (fun _ => strip_bound ..))

theorem make_child (m : Quick Γ M) (c : Quick Γ C) (l : bounded Γ.size (fun i => (C i).length))
    {P : I → Bay.Sheet} (q : Quick Γ (fun i => Bay.gear (P i))) (v : ∀ i, Bay.Usable (P i))
    (u : ∀ i, Bay.Usable (slice (M i) (C i))) :
    Makes Γ (fun i => Bay.clamp (P i) (slice (M i) (C i))) (fun i => (C i).length) := by
  apply (make_slice m c).join
  intro J Δ π p t
  have cost := slice_charge Δ (fun j => M (π j)) (fun j => C (π j))
  apply ((Bay.make_gear t (cost.bound (p.small l)) (fun _ => u _)).slow cost).join
  intro K Ω ρ w y
  exact (Bay.make_clamp (w.get t) ((p.compose w).get q) y
    (fun _ => v _) (fun _ => u _)).slow (Soft.reindex w cost)

end Reach.Rails
