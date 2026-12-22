module
public import Reach.ChosenReads

@[expose] public section

/-! Charging the dual searches, counts, filters, and lookup tables, including repeated records. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {G H : I → Items} {D : I → Tree Nat} {A : I → DF.State} {W : I → List Nat}
  {x y i r : I → Nat} {a : I → Item} {t : I → Options} {b : I → Pick}

theorem make_dist (g : Quick Γ G) (q : Quick Γ x)
    (z : bounded Γ.size (fun i => (G i).length)) :
    Makes Γ (fun i => Image.dist (G i) (x i)) (fun i => (G i).length) := by
  apply (make_erase g).join
  intro J Δ π p h
  have b := (p.small z).add (constant Δ 1).bound
  exact (Distance.quick_bfs h ((p.get q).cons (empty _)) (by simpa [erase] using b)).slow
    (Soft.point fun j => by simp [erase])

theorem make_horiz (g : Quick Γ G) (w : Quick Γ W)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => horiz (G i) (W i)) (fun i => (G i).length + (W i).length) := by
  apply ((make_erase g).relax (b:=fun i => (G i).length + (W i).length)
    (fun i => Nat.le_add_right ..)).join
  intro J Δ π p h
  exact (DF.travel h (p.get w) (by simpa [erase] using p.small z)).relax
    (fun i => by simp [erase])

theorem make_plan (d : Quick Γ D) (g : Quick Γ G) (h : Quick Γ H) (w : Quick Γ W)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length))
    (l : ∀ i, (H i).length ≤ (G i).length) :
    Makes Γ (fun i => plan (D i) (G i) (H i) (W i))
      (fun i => (G i).length + (W i).length) := by
  have u i := Nat.add_le_add_right (l i) (W i).length
  apply ((make_horiz h w (z.le u)).relax u).join
  intro J Δ π p a
  apply Makes.pair
  · exact (make_options (p.get h) (h:=fun j => parent (horiz (H (π j)) (W (π j))))
      (fun _ _ _ _ k => fast_parent (k.get a))).relax
        (fun i => Nat.le_trans (l _) (Nat.le_add_right ..))
  · exact (make_options (p.get g) (h:=fun j => prior (D (π j)) (horiz (H (π j)) (W (π j))))
      (fun _ _ _ _ k => fast_prior (k.get (p.get d)) (k.get a))).relax
        (fun i => Nat.le_add_right ..)

theorem run_charged (g : Quick Γ G) (w : Quick Γ W) (q : Quick Γ x) (k : Quick Γ r)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => run (G i) (W i) (x i) (r i))
      (fun i => (G i).length + (W i).length) := by
  let N i := (G i).length + (W i).length
  have l i : (G i).length ≤ N i := Nat.le_add_right ..
  have m i : (W i).length ≤ N i := Nat.le_add_left ..
  apply ((make_dist g q (z.le l)).relax l).join
  intro J Δ π p d
  apply ((Remainder.run_pick d (p.get k) (p.get w) (p.small (z.le m))).relax
    (b:=fun j => N (π j)) (fun j => m _)).join
  intro K Ω σ t a
  apply ((make_band (t.get d) (t.get (p.get k)) a (t.get (p.get g))).relax
    (b:=fun j => N (π (σ j))) (fun j => l _)).join
  intro M Ξ ρ b h
  have f := (p.compose t).compose b
  exact make_plan (b.get (t.get d)) (f.get g) h (f.get w) (f.small z)
    (fun _ => List.length_filter_le ..)

end Reach.Cotree
