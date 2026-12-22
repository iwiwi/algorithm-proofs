module
public import Reach.ApexAllowed

@[expose] public section

/-! The representative of an original vertex is its computed DFS root. The two spare labels are a dummy component and the auxiliary hub. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}

def owner (g : Source) (x : Nat) := if x < g.n then DF.owner (DF.memory g).1 x else x
def link (g : Source) (x : Nat) := x ≤ g.n ∧ owner g x = x
def spokes (g : Source) := ((List.range (g.n+1)).filter
  (fun x => decide (owner g x = x))).map (fun x => (x,g.n+1))
def augmented (g : Source) := (DF.sym (g.raw ++ spokes g)).filter DF.proper

theorem original (a : x < g.n) (b : y < g.n) :
    owner g x = owner g y ↔ Path (Wave.arc (DF.sym g.raw)) x y := by
  rw [owner,ite_eq_left a,owner,ite_eq_left b]
  exact (DF.embedding g).part _ (List.mem_range.mpr a) _ (List.mem_range.mpr b)

theorem first (p : Path (Wave.arc (DF.sym g.raw)) x y) (b : y < g.n) : x < g.n := by
  induction p with
  | nil => exact b
  | step _ h ih => exact ih (DF.sym_range h).1

theorem fixed (e : x < g.n) : owner g x < g.n ∧ link g (owner g x) := by
  have a := DF.seeded (DF.sym g.raw) (List.mem_range.mpr e)
  have d := DF.promises g
  obtain ⟨r,b,p⟩ := d.first.root_at a
  have f : owner g x = r := by
    rw [owner,ite_eq_left e]; exact (d.member b a).mpr p
  have y := d.first.connects p
  have v := first y e
  rw [f]; exact ⟨v,Nat.le_of_lt v,((original v e).mpr y).trans f⟩

theorem spoke :
    Wave.arc (spokes g) x y ↔ link g x ∧ g.n+1 = y := by
  simp [Wave.arc,spokes,link,Nat.lt_succ_iff]; grind

theorem aug :
    Wave.arc (augmented g) x y ↔ DF.plain (DF.sym g.raw) x y ∨
      (link g x ∧ g.n+1=y) ∨ (link g y ∧ g.n+1=x) := by
  rw [augmented,Wave.arc,DF.proper_iff]
  simp only [DF.plain,DF.sym_iff]
  have u (x y) : Wave.arc (g.raw ++ spokes g) x y ↔
      Wave.arc g.raw x y ∨ link g x ∧ g.n+1=y := List.mem_append.trans (or_congr Iff.rfl spoke)
  rw [u,u]; unfold link; grind

theorem symmetric (g) : both (Wave.arc (augmented g)) := by
  rintro u v h
  obtain ⟨b,d⟩ := DF.proper_iff.mp h
  exact DF.proper_iff.mpr ⟨DF.sym_iff.mpr (DF.sym_iff.mp b).symm,d.symm⟩

theorem proper (g) : DF.plain (augmented g) = Wave.arc (augmented g) := by
  funext x y
  exact propext ⟨And.left,fun a => ⟨a,(DF.proper_iff.mp a).2⟩⟩

end

end Reach.Apex
