module
public import Reach.ApexCost

@[expose] public section

/-! Soft linear initialization for the augmented, re-embedded, expanded and normalized component. No layout is supplied by the input. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}
open Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {D : I → Source} {S : I → Foil.Sheet} {A : I → Wave.Arcs} {R : Source → Nat}

theorem make_draw (q : Quick Γ (fun i => augmented (D i))) (h : Quick Γ (fun i => (D i).n)) :
    Makes Γ (fun i => draw (D i)) (fun i => (D i).n) := by
  have s : Soft Γ (fun i => (augmented (D i)).length + (List.range ((D i).n+2)).length)
      (fun i => (D i).n) := by
    apply ((tinyConst _ 18).times _).weaken
    intro i; rw [List.length_range]; have := aug_size (D i); omega
  have p : Soft Γ (fun i => (D i).n + 2) (fun i => (D i).n) :=
    ((tinyConst _ 2).times _).weaken (by intro; omega)
  apply (h.succ.succ.range.slow p).join
  intro J Δ π t w
  have g := Soft.reindex t s
  exact (DF.make_atlas (t.get q) w (g.bound (t.get h).bound)).slow g

theorem augment_cost : Soft cold (fun g => (augmented g).length) coldCost :=
  linear 16 aug_size
theorem rows_cost : Soft cold (fun g => (rows g).length) coldCost :=
  linear 48 rows_size

theorem make_rows : Makes cold rows coldCost := by
  apply make_augmented.join
  intro J Δ π p q
  apply (make_draw q (p.get cold_n)).join
  intro K Ω ρ w t
  have h := Soft.reindex (p.compose w) augment_cost
  apply ((Wheel.fast_needles t.second (w.get q)).slow h).join
  intro V Ξ σ a v
  apply ((Wheel.make_draw v).slow ((Soft.reindex a h).weaken (by intro; simp [Wheel.needles]))).join
  intro X Φ τ e m
  have d := Soft.reindex ((p.compose w).compose (a.compose e)) (linear 48 strokes_size)
  exact (fast_clean m).slow d

theorem cold_init (t : Quick cold R) :
    Makes cold (fun g => (rows g,marks g (R g))) coldCost := by
  apply make_rows.join
  intro J Δ π p q
  have h := Soft.reindex p rows_cost
  exact (q.cost _).pair ((Foil.make_tags q (p.get t) (h.bound (p.get cold_n).bound)).slow h)

end

end Reach.Apex
