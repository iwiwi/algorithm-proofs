module
public import Reach.PivotTargets

@[expose] public section

/-! An explicit finite encoding of each block. No closure over the original graph is stored. -/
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

abbrev Bundle := List Nat × Nat × List (Nat × Publish.Range)
def bundle (v : List Nat) (d : Same.Block) : Bundle :=
  (d.cells,d.pole,v.map (fun x => (x,d.row x)))

theorem draft_list (l pos n p v) :
    bundle v (draft l pos n p v) =
      let m := mask l pos p v
      let A := targets pos n p m
      (m,p,v.map fun x => (x,rangeRows l A n (pos x))) := by
  simp only [bundle,draft]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.map_congr_left
  intro x h
  rw [save_eq,ite_eq_left h]

theorem make_range_rows (q : Quick Γ l) (h : Access Γ pos) (s : Quick Γ n) (r : Quick Γ v)
    (a : Quick Γ A) (g : ∀ i, ordered (A i)) (m : ∀ i, (A i).length ≤ 2*(v i).length) :
    Makes Γ (fun i => (v i).map fun x => (x,rangeRows (l i) (A i) (n i) (pos i x)))
      (fun i => (l i).length + (v i).length) := by
  let cost i := (l i).length + (v i).length
  apply ((make_both q a s).slow (((tinyConst Γ 2).multiplied cost).weaken
    (by intro i; unfold cost; have := m i; omega))).join
  intro J Δ π p t
  exact ((p.get r).map (m:=fun j x =>
    (x,rangeRows (l (π j)) (A (π j)) (n (π j)) (pos (π j) x))) (by
      intro K Ω ρ x u _ e
      have k := p.compose u
      exact e.pair (fast_range (l:=fun j => l (π (ρ j))) (A:=fun j => A (π (ρ j)))
        (u.get t) (fun _ => g _) (k.get s) (h _ _ _ k e)))).relax
          (fun _ => Nat.le_add_left ..)

theorem make_draft (q : Quick Γ l) (h : Access Γ pos) (s : Quick Γ n) (r : Quick Γ v)
    (g : Quick Γ p) (d : ∀ i, Ordered (n i) (v i)) :
    Makes Γ (fun i => bundle (v i) (draft (l i) (pos i) (n i) (p i) (v i)))
      (fun i => (l i).length + (v i).length) := by
  simp only [draft_list]
  apply (make_mask q h r g).join
  intro J Δ π u m
  apply ((make_targets (pos:=fun j => pos (π j)) (h.get u) (u.get s) (u.get g) m).relax
    (b:=fun j => (l (π j)).length + (v (π j)).length)
    (fun _ => Nat.le_trans (mask_len ..) (Nat.le_add_left ..))).join
  intro K Ω ρ t a
  have y := u.compose t
  exact ((t.get m).cost _).pair (((y.get g).cost _).pair
    (make_range_rows (y.get q) (pos:=fun i => pos (π (ρ i))) (h.get y)
      (y.get s) (y.get r) a (fun _ => sorted_offsets _ _ (mask_order (d _) _ _ _))
        (fun _ => Nat.le_trans (targets_size ..) (Nat.mul_le_mul_left _ (mask_len ..)))))

end Reach.Sweeps
