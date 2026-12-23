module

public import Diameter.Bands.Uniform
public import Diameter.Phase.Uniform
public import Diameter.Hub.Uniform

@[expose] public section

namespace Diameter

/-- A single finite program for all sizes, including unit costs. -/
theorem exact_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Legal →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsDiameter g.graph (some d) ∧ IsReport g.graph d xs ∧
          Within n g.ceiling C t :=
  ⟨_,Instance.uniform Instance.executes _ Analysis.eventually⟩

/-- Darts may be missing or signed under the metric divisibility and
total round-trip promises.
In the finite case the output includes all outgoing eccentricities. -/
theorem signed_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Directed →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t :=
  ⟨_,Instance.signed_uniform Instance.directedExec _ Analysis.eventually⟩

/-- Large integer lengths may also use a supplied list of scale
changes, with a metric promise on the finite case only. -/
theorem banded_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (ss : Scales), g.Banded ss →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.bandInput ss) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t :=
  ⟨_,Instance.band_uniform Instance.bandExec _ Analysis.eventually⟩

/-- The anchor, period and tolerance are supplied. Two derived
tables must have bounded total length in their respective units. -/
theorem phased_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (o : Fin n) (P B : Nat), g.Phased o P B →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.phaseInput o P B) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t :=
  ⟨_,Instance.phase_uniform Instance.phaseExec _ Analysis.eventually⟩

/-- Any number of directions incident to a vertex in os may be improved relative to
the supplied core column. The round-trip promise applies to the core. -/
theorem hub_planar_diameter :
    ∃ (p : Machine.Code) (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int), g.Starred os w →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p (g.hubInput os w) (.pair (.int d) (.seq (xs.map Machine.Word.int))) t ∧
          IsReport g.arcs d xs ∧ Within n g.ceiling C t :=
  ⟨_,Instance.hub_uniform Instance.hubExec _ Analysis.eventually⟩

end Diameter
