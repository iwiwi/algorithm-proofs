module
public import Reach.PivotWork

@[expose] public section

/-! Computing the target subsequence, cutting at a pivot, and enumerating the cyclic offsets in order. -/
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

theorem make_mask (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v) (g : Quick Γ p) :
    Makes Γ (fun i => mask (l i) (pos i) (p i) (v i))
      (fun i => (l i).length + (v i).length) := by
  apply ((make_reached q (h.atArg g)).relax (b:=fun i => (l i).length + (v i).length)
    (fun _ => Nat.le_add_right ..)).join
  intro J Δ π k t
  exact ((k.get r).filter (m:=fun j y => (Sparse.run (l (π j)) (pos (π j) (p (π j)))).seen (pos (π j) y))
    (fun _ _ _ d _ a => ((d.get t).get (h _ _ _ (k.compose d) a)).isSome.congr
      (fun _ => reached_eq ..))).relax (fun _ => Nat.le_add_left ..)

theorem mask_len (l pos p v) : (mask l pos p v).length ≤ v.length := List.length_filter_le ..

theorem read_offset (h : Quick Γ n) (t : Quick Γ p) (d : Quick Γ y) :
    Quick Γ (fun i => offset (n i) (p i) (y i)) :=
  t.ifLe d (d.sub t) ((h.add d).sub t)

theorem make_order (r : Quick Γ v) (g : Quick Γ p) :
    Makes Γ (fun i => order (p i) (v i)) (fun i => (v i).length) := by
  have m := r.filter (m:=fun i y => decide (p i ≤ y)) (fun _ _ _ s _ z => (s.get g).le z)
  have w := r.filter (m:=fun i y => decide (y < p i)) (fun _ _ _ s _ z => z.lt (s.get g))
  apply (m.pair w).join
  intro J Δ π t a
  exact a.first.appendBound a.second (fun _ => List.length_filter_le ..)

theorem make_targets (h : Access Γ pos) (s : Quick Γ n) (g : Quick Γ p) (r : Quick Γ v) :
    Makes Γ (fun i => targets (pos i) (n i) (p i) (v i)) (fun i => (v i).length) := by
  apply (make_order r g).join
  intro J Δ π t a
  apply (a.map (m:=fun j y => (offset (n (π j)) (p (π j)) y,pos (π j) y))
    (fun _ _ _ d _ z =>
      let k := t.compose d
      (read_offset (k.get s) (k.get g) z).pair (h _ _ _ k z))).slow
  have u := (tinyConst Δ 2).multiplied (fun j => (v (π j)).length)
  apply u.weaken
  intro j
  rw [order,List.length_append,Nat.two_mul]
  exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)

end Reach.Sweeps
