module

public import Diameter.HeavyReady

@[expose] public section

/-!
# Selecting one prepared index per consecutive run of winning subblocks
-/

namespace Diameter.Cuts.Frame.Heavy

open Window Envelope Names Minima

variable {X U : Type} {b m n H : Nat} {c : Cuts b m} {d : Cuts b n} {q : Heavy X U c d}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {S : Shared} {r : SheetRows}

abbrev chosen (q : Heavy X U c d) (u : U) (j : Nat) := q.coordinate u j q.minima.out

def priceAt (q : Heavy X U c d) (u : U) (j : Nat) :=
  value q.localSheet q.minima.out (q.weights.code u).tag (q.targets.get j) +
    (q.weights.code u).initial

abbrev code (q : Heavy X U c d) (u : U) (j : Nat) := (q.build.out.offer u j).out

variable (g : q.Good f w) (u : U)
include g

theorem Good.first (j : Nat) :
    First (q.vals f) (q.weights.value (q.weights.code u).tag) q.I.In
      (q.targets.get j) (q.chosen u j) :=
  (min_exact g.left q.weights (g.right.mem u)).first _

theorem Good.limit (j : Nat) : q.chosen u j < c.len q.index :=
  indexIn.mp (g.first u j).1

theorem Good.priceAt (j : Nat) :
    q.priceAt u j = q.vals f (q.targets.get j) (q.chosen u j) +
      q.weights.value (q.weights.code u).tag (q.chosen u j) + (q.weights.code u).initial :=
  congrArg (· + (q.weights.code u).initial)
    ((min_exact g.left q.weights (g.right.mem u)).eq _)

theorem Good.scores : Scores c q.index q.targets f (w u) (q.priceAt u) := by
  apply score
  intro j _
  apply Window.minimum_shift _ ((min_exact g.left q.weights (g.right.mem u)).minimum _)
  intro z h
  exact (g.right.read u _ (indexIn.mp h)).trans (Int.add_comm ..)

theorem Good.active (j : Nat) :
    let z := q.chosen u j
    let hit := (q.fine (q.block z)).code u
    let k := (q.code u j).id
    q.P.Active k ∧ q.position k = (q.K z).lo ∧ q.numberAt k = hit.tag := by
  let z := q.chosen u j
  let r := ((q.fine (q.block z)).code u).tag
  let k := q.id (q.K z).lo r
  have lt : r < q.scale.names := g.fine.tag _ _
  have x : q.position k = (q.K z).lo := by
    rw [position]
    unfold k id
    rw [Nat.mul_add_div g.pos,Nat.div_eq_of_lt lt,Nat.add_zero]
  have y : q.numberAt k = r := by
    unfold numberAt k id
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  refine ⟨⟨?_,?_⟩,x,y⟩
  · have lo : (q.K z).lo+1 ≤ c.len q.index :=
      Nat.lt_of_le_of_lt (q.K z).order (q.cuts.fits ..)
    have e := Nat.mul_le_mul_left q.scale.names lo
    rw [Nat.mul_succ] at e
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) e
  change q.active k = true
  have t : q.block (q.K z).lo = q.block z := q.cuts.normal _ _
  rw [Heavy.active,x,y,t,decide_eq_true_eq]
  exact (g.fine.ok _).mem _

theorem Good.answer (j : Nat) :
    q.priceAt u j = q.P.norm (q.code u j).id j + (q.code u j).shift := by
  let z := q.chosen u j
  let e := q.code u j
  have hit : q.block (q.K z).lo = q.block z := q.cuts.normal _ _
  have first := (g.first u j).restrict (q.cuts.containsAt q.index (g.limit u j))
    (fun _ h => indexIn.mpr (q.cuts.strictAt _ _ h))
  have low : MinimumOn (q.vals f (q.targets.get j)) (w u ∘ c.col q.index)
      (q.K z).In (q.priceAt u j) := by
    rw [g.priceAt]
    exact Window.minimum_shift (fun _ h =>
      (g.right.read u _ (q.cuts.strictAt _ _ h)).trans (Int.add_comm ..)) first
  obtain ⟨valid,pos,tag⟩ := g.active u j
  have a := (g.cell valid).minimum (q.targets.get j)
  apply Window.minimum_unique low
  have eq : q.subquery e.id =
      q.cuts.recipe q.index q.fine z ((q.fine (q.block z)).code u).tag := by
    rw [subquery,pos,tag]
    have t := q.cuts.part_eq q.index hit
    unfold block at hit
    dsimp only [recipe]
    rw [t,hit]
  change MinimumOn _ (q.subquery e.id).weight (q.subquery e.id).part.In _ at a
  rw [eq] at a
  exact Window.minimum_shift (fun _ h => q.cuts.weight q.index q.fine g.fine z u h) a

end Diameter.Cuts.Frame.Heavy
