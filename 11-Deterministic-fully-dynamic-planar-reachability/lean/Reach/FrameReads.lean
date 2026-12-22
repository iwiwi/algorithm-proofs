module
public import Reach.DoubleBoxes

@[expose] public section

/-! Uniform indexed access to a contour and construction of the exposed subsequence from scratch. -/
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
variable {c : I → Frame Nat} {E : I → Net Nat} {T : I → PredV Nat}

structure Nav (Γ : Env I) (c : I → Frame Nat) : Prop where
  size : ∀ u, Quick Γ (fun i => (c i).len u)
  visit : ∀ u, Access Γ (fun i => (c i).port u)
  rank : Access Γ (fun i => (c i).rank)
  side : Access Γ (fun i => (c i).side)

theorem Nav.get (h : Nav Γ c) (p : Link Γ Δ π) :
    Nav Δ (fun j => c (π j)) :=
  by
    refine ⟨fun _ => p.get (h.size _),?_,?_,?_⟩
    · intro u K Ω ρ x k a; exact h.visit u _ _ _ (p.compose k) a
    · intro K Ω ρ x k a; exact h.rank _ _ _ (p.compose k) a
    intro K Ω ρ x k a; exact h.side _ _ _ (p.compose k) a

theorem Nav.total (h : Nav Γ c) : Quick Γ (fun i => Contours.total (c i)) :=
  (h.size false).add (h.size true)

def budget (c : Frame Nat) (l : List Arc) := l.length + Contours.total c

theorem make_source (h : Nav Γ c) (u : Bool) :
    Makes Γ (fun i => allAt ((c i).port u) (List.range ((c i).len u)))
      (fun i => (c i).len u) := by
  apply (h.size u).range.join
  intro J Δ π p a
  exact (make_starts ((h.get p).visit u) a).relax (by intro i; simp)

theorem make_exposed (q : Quick Γ l) (h : Nav Γ c) (u : Bool) :
    Makes Γ (fun i => Code.exposed (c i) (l i) u) (fun i => budget (c i) (l i)) := by
  let w i := budget (c i) (l i)
  have le (v : Bool) (i) : (c i).len v ≤ w i :=
    Nat.le_trans (each_part _ _) (Nat.le_add_left ..)
  apply (((make_source h (!u)).relax (le _)).pair ((h.size u).range.relax (le _))).join
  intro J Δ π p a
  apply ((make_ahead (p.get q) a.first).relax (b:=fun j => w (π j)) (by
    intro j; simp only [allAt,List.length_map,List.length_range]
    exact Nat.add_le_add_left (each_part ..) _)).join
  intro K Ω ρ v r
  let ν i := π (ρ i)
  apply ((v.get a.second).filter (m:=fun j i =>
    ((forward (l (ν j)) (allAt ((c (ν j)).port (!u)) (List.range ((c (ν j)).len (!u))))).owner
      ((c (ν j)).port u i) |>.isSome)) _).relax
  · intro i; rw [List.length_range]; exact le _ _
  intro M Ξ σ x d _ g
  exact (((d.get r).get ((h.visit u) _ _ _ ((p.compose v).compose d) g)).isSome).congr
    (by intro; rw [ahead_eq _ (startsAt ..)])

theorem exposed_size (c l u) : (Code.exposed c l u).length ≤ (c : Frame Nat).len u :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

end Reach.Sweeps
