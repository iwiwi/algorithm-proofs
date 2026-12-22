module
public import Reach.ApexClean

@[expose] public section

/-! A single hierarchy for every original source, with at most 48(n + 1) distinct rows and the common reserve for every level. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}

open Tape Flux Wheel
abbrev Shape (g : Source) := Wheel.Component (augmented g) (draw g).2
def strokes (g : Source) := Wheel.draw (needles (draw g).2 (augmented g))
def rows (g : Source) := clean (strokes g)
def marks (g : Source) (R : Nat) := Foil.tags (rows g) R

theorem aug_size (g) : (augmented g).length ≤ 16*(g.n+1) := by
  apply Nat.le_trans (List.length_filter_le ..)
  rw [DF.sym_length,List.length_append,spokes,List.length_map]
  have := DF.raw_length_le g
  have := List.length_filter_le (fun x => decide (owner g x = x)) (List.range (g.n+1))
  rw [List.length_range] at this
  omega

theorem strokes_size (g) : (strokes g).length ≤ 48*(g.n+1) := by
  have e := draw_bound (needles (draw g).2 (augmented g))
  rw [needles,List.length_map] at e
  exact Nat.le_trans e (by have := aug_size g; omega)

theorem rows_size (g) : (rows g).length ≤ 48*(g.n+1) :=
  Nat.le_trans (clean_size _) (strokes_size _)

theorem table (c : Shape g) :
    Foil.Table c.f.ends c.f.rot (label c.f) c.f.rank (name c.f) (rows g) :=
  clean_table c.proof.written.table

theorem once (g : Source) : (rows g).Nodup := by
  obtain ⟨c⟩ := component g
  exact clean_once c.proof.written.table

theorem planted (c : Shape g) {R} (w : 0 < R) :
    Foil.Planted c.f.ends (c.f.labels c.L) (label c.f) (marks g R) R (rows g).length := by
  letI : Nonempty c.f.Edge := ⟨.inl (Classical.choice c.proof.root)⟩
  exact Foil.planted (table c) (c.f.sphere c.proof.sphere c.proof.all c.proof.root)
    c.f.orders (c.f.labels_all c.proof.all) (c.f.cubic c.proof.sphere.labels) w

theorem base (c : Shape g) {R} (w : 0 < R) :
    ∃ H, Rails.Base c.f.ends c.f.side c.f.rot (label c.f) c.f.rank (name c.f)
      (rows g) (marks g R) (c.f.labels c.L) H (allDarts c.L) (c.f.faces c.U c.W) := by
  have s := c.f.sphere c.proof.sphere c.proof.all c.proof.root
  have non : Nonempty c.f.Edge := ⟨.inl (Classical.choice c.proof.root)⟩
  have a := c.f.labels_all c.proof.all
  have b := c.f.cubic c.proof.sphere.labels
  obtain ⟨H,t⟩ := Bracket.from_sheet (table c) s.vertices s.labels a b
    (Naming.has_dart s.connected non) (planted c w)
  exact ⟨H,s,c.f.orders,a,c.f.loopless,b,t⟩

end

end Reach.Apex
