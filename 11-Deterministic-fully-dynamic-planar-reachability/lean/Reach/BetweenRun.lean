module
public import Reach.BetweenKeys

@[expose] public section

/-! Producing every cross-boundary row, with all sweeps, vectors and compacted offsets charged. -/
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

theorem make_acrossR (h : Nav Γ c) (r : Quick Γ v) (u : Bool)
    (k : ∀ i, (v i).length ≤ (c i).len u) :
    Makes Γ (fun i => acrossR (c i) (v i) u) (fun i => (v i).length) := by
  apply (r.zipIdx ((h.size u).bound.le k)).join
  intro J Δ π p z
  exact (z.map (m:=fun j t => ((c (π j)).port u t.1,0,t.2)) (fun _ _ _ f _ a =>
    (h.visit u _ _ _ (p.compose f) a.first).pair ((constant _ 0).pair a.second))).relax
      (b:=fun j => (v (π j)).length) (by intro i; simp)

theorem make_acrossL (q : Quick Γ l) (h : Nav Γ c) (r : Quick Γ v) (u b : Bool)
    (k : ∀ i, (v i).length ≤ (c i).len u) :
    Makes Γ (fun i => acrossL (c i) (l i) (v i) u b) (fun i => budget (c i) (l i)) := by
  let w i := budget (c i) (l i)
  have z := (h.size u).bound.le k
  have d i := Nat.le_trans (k i) (each_part _ _)
  apply (((r.vector z).pair (r.length z)).relax (b:=w)
    (fun i => Nat.le_trans (d i) (Nat.le_add_left ..))).join
  intro J Δ π p t
  have a : Access Δ (fun j => localPos ((c (π j)).port u) (v (π j))) := by
    intro K Ω ρ x l m
    exact h.visit u _ _ _ (p.compose l) (read_point (l.get t.first) m)
  apply (((make_boxes (p.get q) (pos:=fun j => localPos ((c (π j)).port u) (v (π j))) @a t.second).relax
    (b:=fun j => w (π j)) (fun j => Nat.add_le_add_left (d _) _)).pair
    ((p.get (h.size (!u))).range.relax (b:=fun j => w (π j))
      (fun _ => Nat.le_trans (each_part ..) (Nat.le_add_left ..)))).join
  intro K Ω ρ m z
  let ν j := π (ρ j)
  apply (z.second.map (m:=fun j i =>
    let x := (c (ν j)).port (!u) i
    (x,0,Code.boxes (l (ν j)) (localPos ((c (ν j)).port u) (v (ν j))) (v (ν j)).length x b))
    _).relax
  · intro j; rw [List.length_range]; exact Nat.le_trans (each_part ..) (Nat.le_add_left ..)
  intro Z Ξ σ x e _ j
  have y := h.visit (!u) _ _ _ ((p.compose m).compose e) j
  exact y.pair ((constant _ 0).pair
    (fast_boxes (l:=fun i => l (ν (σ i)))
      (pos:=fun i => localPos ((c (ν (σ i))).port u) (v (ν (σ i)))) (e.get z.first)
      ((m.compose e).get t.second) y b))

theorem make_acrossB (q : Quick Γ l) (h : Nav Γ c) (r : Quick Γ v) (u b : Bool)
    (k : ∀ i, (v i).length ≤ (c i).len u) :
    Hub.Stored Γ (fun i => acrossB (c i) (l i) (v i) u b)
      (fun i => budget (c i) (l i)) (fun i => total (c i)) := by
  have d i := Nat.le_trans (k i) (each_part _ _)
  apply make_ranges (make_acrossL q h r u b k)
    ((make_acrossR h r u k).relax (fun i => Nat.le_trans (d i) (Nat.le_add_left ..)))
  · exact Soft.point (by intro i; simp [acrossL]; exact Nat.le_succ_of_le (each_part ..))
  · exact Soft.point (by intro i; simp [acrossR]; exact Nat.le_succ_of_le (d _))
  exact Soft.point (by intro i; unfold budget; omega)

theorem make_between (q : Quick Γ l) (h : Nav Γ c) (u : Bool) :
    Hub.Stored Γ (fun i => between (c i) (l i) u)
      (fun i => budget (c i) (l i)) (fun i => total (c i)) := by
  apply Hub.Stored.stage (make_exposed q h u)
  intro J Δ π p a
  exact (make_acrossB (p.get q) (h.get p) a u false (fun _ => exposed_size ..)).plus
    (make_acrossB (p.get q) (h.get p) a u true (fun _ => exposed_size ..))
    (Soft.point (by intro; unfold budget; omega))

end Reach.Sweeps
