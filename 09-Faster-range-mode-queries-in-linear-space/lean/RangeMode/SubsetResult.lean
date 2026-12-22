module

public import RangeMode.SubsetLists

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

namespace Grid

theorem covered {g : Grid} {P : Prefixes} {m : Mem}
    (h : g.Ready P) (hm : Agrees g.count m (g.first P)) (i : Nat) :
    Family.Covers g.p.b.p g.s.C (g.codes m i)
      (g.p.b.quotient ((g.design P i).restrict P)) (g.atlas P) := by
  have hc {r : Nat} (hr : r < g.p.b.p.A) : g.codes m i r = g.s.desc (g.select P i) r :=
    Shape.code_eq (block_ok hm i) (by rw [g.eqA]; exact hr)
  refine ⟨fun r hr => by rw [hc hr]; exact g.s.desc_lt _ _,?_⟩
  intro j _ r hr a ha
  have hx : pair g.p.b.p.t r a < g.s.D := by rw [g.eqD]; exact pair_lt hr ha
  rw [projection h i j hx,Shape.laneID,atlas,g.eqT,pair_fst ha,pair_snd ha,pair_fst ha,pair_snd ha,hc hr]

theorem linked {g : Grid} {P : Prefixes} {m : Mem} (h : g.Ready P)
    (hm : Agrees g.count m (g.first P)) :
    g.p.Linked g.s.C (g.design P) P (g.atlas P) (g.codes m) := by
  refine ⟨?_,fun i _ => covered h hm i,?_,?_⟩
  · intro i _
    rw [← g.eqD]
    exact Shape.entry_good (h.room _) g.spare
  · intro j _ k _
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (h.bound _ _)
  · intro i _
    exact ⟨h.wide,fun _ _ _ _ he => h.mono _ _ _ he,fun _ _ _ => h.bound _ _⟩

def words (g : Grid) := g.s.tableSize + (g.count + g.p.cells g.s.C)
def write (g : Grid) (P : Prefixes) : Mem :=
  append g.s.tableSize g.s.table (append g.count (g.first P)
    (g.p.write g.s.C (g.design P) P (g.atlas P)))
def query (g : Grid) (P : Prefixes) (m : Mem) (i j : Nat) :=
  let f := view m g.s.tableSize
  g.p.query g.s.C (g.codes f) (g.lists m f P) P (view f g.count) i j

theorem query_ok {g : Grid} {P : Prefixes} {m : Mem} {i j : Nat}
    (he : g.p.b.Enabled) (h : g.Ready P) (hij : i ≤ j) (hj : j < g.p.b.Q)
    (hm : Agrees g.words m (g.write P)) :
    let v := g.query P m i j
    v.time ≤ g.p.queryTime ∧ v.val < g.p.b.Q ∧
      ∀ k < g.s.U, g.select P (g.p.slot i j) k → g.p.b.good P i j k →
        Gate.Plan.Top P g.p.b.Q i j k → score P i j k ≤ score P i j v.val := by
  have h₁ := left_part (right_part hm)
  obtain ⟨ht,hv,hh⟩ := Gate.Plan.query_ok he (linked h h₁) hij hj (right_part (right_part hm))
  dsimp only [query]
  rw [lists_ok (left_part hm) h₁]
  refine ⟨ht,hv,?_⟩
  intro k hk hs
  apply hh
  rw [Gate.Plan.Included,← g.eqD]
  exact Shape.entry_covers (h.room _) hk hs

end Grid

end RangeMode.Subset
