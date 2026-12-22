module
public import Reach.WheelBuckets

@[expose] public section

/-! From the original unembedded input to a keyed family of rotation sheets and selected trees. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}

open Process
noncomputable section
variable {g : Source} {q : DF.Atlas} {H : Wave.Arcs}


abbrev Forest := Tree (Foil.Sheet × Foil.Tags)

def sections (g : Source) := lines (DF.memory g) (DF.sym g.raw)
def localList (g : Source) (i : Nat) := part (DF.memory g) (DF.sym g.raw) i
def forest (g : Source) (R : Nat) : Forest := batches (DF.memory g) (DF.sym g.raw) R

theorem init {r : Source → Nat} (l : Quick cold r) :
    Makes cold (fun g => forest g (r g)) coldCost := by
  apply DF.charged.join
  intro J Δ π p q
  apply (p.lift ((DF.make_sym cold_raw).slow DF.raw_soft)).join
  intro K Ω ρ h y
  have d := p.compose h
  have e (g : Source) : (DF.sym g.raw).length ≤ 14 * g.n := by
    rw [DF.sym_length]
    have := DF.raw_length_le g
    omega
  exact (make_batches (h.get q) y (d.get l)
      (d.small (((constant cold 14).mul cold_n).bound.le e))).slow
    (Soft.reindex d (((tinyConst cold 14).multiplied coldCost).weaken e))

theorem component (m : i ∈ keys (sections g)) : Nonempty (Component (localList g i) (DF.memory g).2) :=
  has_part (DF.embedding g) (DF.promises g) m

theorem forest_hit (m : i ∈ keys (sections g)) (pos : 0 < R) :
    ∃ z, (forest g R).get i = some z ∧ z.1.length ≤ 3*(localList g i).length ∧
      ∃ c : Component (localList g i) (DF.memory g).2,
        Foil.Table c.f.ends c.f.rot (Wheel.label c.f) c.f.rank (name c.f) z.1 ∧
        Foil.Planted c.f.ends (c.f.labels c.L) (Wheel.label c.f) z.2 R z.1.length := by
  obtain ⟨c⟩ := component m
  refine ⟨_,batch_get (job (DF.memory g) R) m,?_,c,c.proof.exact pos⟩
  change (draw (needles (DF.memory g).2 (localList g i))).length ≤ _
  simpa only [needles,List.length_map] using draw_bound (needles (DF.memory g).2 (localList g i))

theorem total_length (g : Source) :
    ((keys (sections g)).map (fun i => (localList g i).length)).sum ≤ 14*g.n := by
  apply Nat.le_trans (widths_total (sections g) (unique_nodup _))
  apply Nat.le_trans (line_length ..)
  rw [DF.sym_length]
  have := DF.raw_length_le g
  omega

end

end Reach.Wheel
