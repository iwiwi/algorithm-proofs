module

public import Diameter.EdgeOrder

@[expose] public section

/-!
# Restoring the absolute column offsets and priority penalties
-/

namespace Diameter.Cuts.Frame

open Meter Planar.QCircuit Planar.Credit Envelope Names

variable {b m n T R : Nat} {c : Cuts b m} {d : Cuts b n}
  {es : Pairs} {a : Frame c d} {i : Fin m} {zs : List (Item m n)}
  {U : Type} {t : Sheets U n} {w : U → Fin b → Int} {j : Fin n}

def scaled (c : Cuts b m) (i : Fin m) (v : Fin b → Int) (z : Int) (k : Nat) :=
  v (c.after i k) - z

theorem test_at (ne : a.parent j ≠ i) (full : Full d w R t) (u : U)
    (v : Fin b → Int) (z : Int) (k : Nat) (lo : (piece c d i j).lo ≤ k)
    (hi : k ≤ (piece c d i j).hi) :
    (a.query i t u j).bound ≤ scaled c i v z k +
      (a.admissible i t).value (piece c d i j) (a.query i t u j).name k ↔
    Ahead i.val (a.parent j).val z (w u (c.after i k)+v (c.after i k)) := by
  have neq : i.val ≠ (a.parent j).val := fun e => ne (Fin.ext e.symm)
  rw [ahead_iff neq]
  obtain ⟨l,e⟩ := a.column ne k lo hi
  change penalty _ _ - ((t j).code u).initial ≤ _ +
    (t (Fan.point d.pos j.val)).value ((t j).code u).tag (k-(piece c d i j).lo) ↔ _
  have value := (full.ok j).read u _ l
  rw [row,←e] at value
  rw [d.at_id,scaled]
  unfold Sheet.value at *
  omega

theorem test (ne : a.parent j ≠ i) (full : Full d w R t) (u : U)
    (v : Fin b → Int) (z : Int) :
    (∀ k, (piece c d i j).lo ≤ k → k ≤ (piece c d i j).hi →
      (a.query i t u j).bound ≤ scaled c i v z k +
        (a.admissible i t).value (piece c d i j) (a.query i t u j).name k) ↔
    ∀ x, d.Has x j → Ahead i.val (a.parent j).val z (w u x+v x) := by
  constructor
  · intro all x mem
    obtain ⟨l,h⟩ := a.back ne mem
    have t := (test_at ne full u v z _ l h).mp (all _ l h)
    rwa [c.after_past] at t
  intro all k lo hi
  exact (test_at ne full u v z _ lo hi).mpr (all _ (a.within ne k lo hi))

theorem Sorted.pass (q : Sorted a es i zs) (simple : ¬ Adj es i.val i.val)
    (full : Full d w R t) (u : U) (v : Fin b → Int) (z : Int) :
    (∀ y ∈ a.list i t u zs, ∀ k, y.block.lo ≤ k → k ≤ y.block.hi →
      y.bound ≤ scaled c i v z k + (a.admissible i t).value y.block y.name k) ↔
    NeighborTests c es (fun x => w u x + v x) i z := by
  constructor
  · intro all y adj x mem
    let j := a.small.owner x
    have id : a.parent j = y :=
      (a.parent_eq _ (a.small.has x)).symm.trans (a.big.owns.mpr mem)
    have ne : a.parent j ≠ i := by
      rw [id];rintro rfl;contradiction
    have hit : (i,j) ∈ zs := (q.mem j).mpr ⟨ne,by rw [id];exact adj⟩
    have r := (test ne full u v z).mp
      (all _ (List.mem_map.mpr ⟨(i,j),hit,rfl⟩)) x (a.small.has x)
    rwa [id] at r
  intro all y hy
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
  obtain ⟨ne,adj⟩ := q.info e he
  exact (test ne full u v z).mpr fun x mem => all _ adj x (a.parent_mem _ mem)

end Diameter.Cuts.Frame
