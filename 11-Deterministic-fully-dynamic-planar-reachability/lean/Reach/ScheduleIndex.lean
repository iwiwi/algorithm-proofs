module
public import Reach.LookupUnique

@[expose] public section

/-! Pack the signed lexicographic keys into the word model. Sentinels are within the same bounds as genuine extrema. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def priority (k : Nat) (z : LR.Key) : Nat :=
  if z.1 then (k-z.2.1)*(k+1)+(k-z.2.2) else (k+1+z.2.1)*(k+1)+z.2.2

def FitsKey (k : Nat) (z : LR.Key) := z.2.1 ≤ k ∧ z.2.2 ≤ k

theorem priority_le {a b : LR.Key} {k : Nat} (p : FitsKey k a) (q : FitsKey k b)
    (l : priority k a ≤ priority k b) : LR.Le a b := by
  obtain ⟨s,i,j⟩ := a
  obtain ⟨t,u,v⟩ := b
  cases s <;> cases t <;> simp [priority,FitsKey,LR.Le] at *
  all_goals
    have := pack_le (by omega) l
    first | omega | constructor <;> intros <;> omega

namespace View
variable (g : View A E)
include g

theorem pre_cap (h : has A x) : pre A x ≤ A.2 :=
  Nat.le_of_lt (Nat.lt_trans (g.bounds h).2.1 (g.bounds h).2.2)

theorem level_cap (e : Back A E) : g.family.height e ≤ A.2 :=
  g.pre_cap (g.source (g.symm e.property.1))

theorem key_cap (a : Branch A E) : FitsKey A.2 (g.layout.weight a) := by
  by_cases h : ∃ e, g.family.ret a e
  · obtain ⟨e,h⟩ := h
    obtain ⟨l,t,_,p⟩ := g.layout.weight_key h
    rw [p]
    exact ⟨g.level_cap t,g.level_cap l⟩
  obtain ⟨l,u⟩ := g.layout.empty h
  change LR.hi (g.layout.localSpan a) ≤ A.2 ∧ LR.lo (g.layout.localSpan a) ≤ A.2
  rw [l,u]
  exact ⟨Nat.zero_le _,g.pre_cap (g.from_arm _)⟩

def directory (A : State) (E : Wave.Arcs) := table (answers A E).2

theorem key_found (a : Branch A E) :
    (directory A E).get (pair (src a) (dst a)) = some (g.layout.weight a) :=
  table_unique (g.layout.weights a)

end View

end Reach.DF
