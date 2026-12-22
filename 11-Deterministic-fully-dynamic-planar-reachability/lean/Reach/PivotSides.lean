module
public import Reach.PivotTrim

@[expose] public section

/-! The two subsequences are constructed by filtering local indices against an explicit mark table. -/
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

variable {c d : I → Same.Block} {side : I → Nat → Bool}

theorem make_child (q : Quick Γ (fun i => vector (v i))) (m : Quick Γ (fun i => (v i).length))
    (r : Quick Γ (fun i => (c i).cells)) (s : Quick Γ (fun i => (d i).cells))
    (a : ∀ i, (c i).cells.length ≤ (v i).length) (b : ∀ i, (d i).cells.length ≤ (v i).length)
    (h : Access Γ side) :
    Makes Γ (fun i => child (v i) (c i) (d i) (side i)) (fun i => (v i).length) := by
  apply (r.appendBound s a).join
  intro J Δ π p t
  apply ((make_marks t).slow (b:=fun j => (v (π j)).length)
    (((tinyConst Δ 2).multiplied _).weaken (by
      intro j; rw [List.length_append,Nat.two_mul]; exact Nat.add_le_add (a _) (b _)))).join
  intro K Ω ρ u z
  have g := p.compose u
  apply (g.lift m.range).join
  intro M Ξ σ k e
  have w := g.compose k
  exact (e.chooseMap (p:=fun j i => !marks ((c (π (ρ (σ j)))).cells ++ (d (π (ρ (σ j)))).cells)
    (point (v (π (ρ (σ j)))) i) && side (π (ρ (σ j))) i)
    (m:=fun j => point (v (π (ρ (σ j)))))
    (fun _ _ _ y _ x =>
      let f := w.compose y
      (fast_marks z _ _ _ (k.compose y) (read_point (f.get q) x)).neg.both (h _ _ _ f x))
    (fun _ _ _ y _ x => read_point ((w.compose y).get q) x)).relax (by intro i; simp)

theorem fast_inner (q : Quick Γ o) : Access Γ (fun i => inner (o i)) :=
  fun _ _ _ p x =>
    let k := choice_read (p.get q)
    ((k.first.le x).both (x.lt k.second.first)).congr
      (by intro j; apply Bool.eq_iff_iff.mpr; simp [inner,toChoice]; exact and_congr decide_eq_true_iff decide_eq_true_iff)

theorem fast_outer (q : Quick Γ o) : Access Γ (fun i => outer (o i)) :=
  fun _ _ _ p x =>
    let k := choice_read (p.get q)
    ((x.lt k.first).orElse (k.second.first.le x)).congr
      (by intro j; apply Bool.eq_iff_iff.mpr; simp [outer,toChoice]; exact or_congr decide_eq_true_iff decide_eq_true_iff)

theorem emit_length (l pos n v t) : (emit l pos n v t).cells.length ≤ v.length := by
  cases t
  · exact Nat.zero_le _
  exact mask_len ..

theorem child_length (v c d s) : (child v c d s).length ≤ v.length := by
  simp only [child,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

end Reach.Sweeps
