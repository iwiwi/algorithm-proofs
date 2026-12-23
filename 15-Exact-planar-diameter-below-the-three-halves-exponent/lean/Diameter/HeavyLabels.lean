module

public import Diameter.Heavy

@[expose] public section

namespace Diameter.Envelope.Plan

theorem extremes {js : List Nat} (ord : js.Pairwise (· < ·)) (ne : js ≠ []) :
    (endpoints js).1 ∈ js ∧ (endpoints js).2 ∈ js ∧
    ∀ j ∈ js, (endpoints js).1 ≤ j ∧ j ≤ (endpoints js).2 := by
  have low (a : List Nat) (u : a.Pairwise (· < ·)) (v : a ≠ []) :
      a.head?.getD 0 ∈ a ∧ ∀ x ∈ a, a.head?.getD 0 ≤ x := by
    cases a with
    | nil => contradiction
    | cons x xs =>
      refine ⟨List.mem_cons_self ..,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl|m
      · exact Nat.le_refl _
      exact Nat.le_of_lt ((List.pairwise_cons.mp u).1 _ m)
  have high (a : List Nat) (u : a.Pairwise (· > ·)) (v : a ≠ []) :
      a.head?.getD 0 ∈ a ∧ ∀ x ∈ a, x ≤ a.head?.getD 0 := by
    cases a with
    | nil => contradiction
    | cons x xs =>
      refine ⟨List.mem_cons_self ..,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl|m
      · exact Nat.le_refl _
      exact Nat.le_of_lt ((List.pairwise_cons.mp u).1 _ m)
  obtain ⟨m,l⟩ := low js ord ne
  obtain ⟨n,h⟩ := high js.reverse (List.pairwise_reverse.mpr ord) (by simpa)
  rw [←List.getLast?_eq_head?_reverse,List.mem_reverse] at n
  rw [←List.getLast?_eq_head?_reverse] at h
  have e : js.headD 0 = js.head?.getD 0 := by cases js <;> rfl
  simp only [endpoints,e]
  exact ⟨m,n,fun x mx => ⟨l _ mx,h _ (List.mem_reverse.mpr mx)⟩⟩

end Diameter.Envelope.Plan

namespace Diameter.Cuts.Frame.Heavy

open Window Envelope Names Minima Planar.Credit Planar.QCircuit

variable {X U : Type} {b m n : Nat} {c : Cuts b m} {d : Cuts b n} {q : Heavy X U c d}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {k : Nat} (g : q.Good f w)
include g

theorem Good.home (j : Nat) :
    (q.P.home j).val = bin (q.vals f) q.scale.cap q.scale.barrier q.gaps.short (q.targets.get j) +
      bin (q.vals f) q.scale.innerCap q.scale.inner q.gaps.near (q.targets.get j) := by
  refine seat_eq g.left _ _ _ _ ?_ g.cut.sub _
  intro i h
  have v : i < c.lastIndex q.index := (g.cut.part.inside i h).2
  have := c.endIndex q.index;omega

theorem Good.live (h : q.P.Active k) :
    q.position k < c.len q.index ∧ q.numberAt k < (q.fine (q.block (q.position k))).count := by
  have k₀ : k < q.scale.names*c.len q.index := h.1
  rw [Nat.mul_comm] at k₀
  exact ⟨(Nat.div_lt_iff_lt_mul g.pos).mpr k₀,decide_eq_true_iff.mp h.2⟩

theorem Good.mask (x y : X) {i : Nat} (h : i ∈ q.gaps.short) :
    moved q.view x y i = moved (q.vals f) x y i := by
  have v : i < c.lastIndex q.index := (g.cut.part.inside i h).2
  have := c.endIndex q.index
  have eq (x : X) (j : Nat) (lt : j < c.len q.index) : q.view x j = q.vals f x j :=
    (g.left.read _ j lt).symm
  rw [moved,moved,Window.delta,Window.delta,Window.delta,Window.delta]
  simp only [eq _ (i+1) (by omega),eq _ i (by omega)]

theorem Good.mark (js : List Nat) (k : Nat) :
    let x := q.targets.get (Plan.endpoints js).1
    let y := q.targets.get (Plan.endpoints js).2
    q.P.assigned js k = Window.number (moved (q.vals f) x y)
      q.gaps.short q.gaps.long q.gaps.near q.scale.barrier q.scale.names (q.K (q.position k)) (q.numberAt k) := by
  have eq (x y z) : prior q.gaps.short (moved q.view x y) z =
      prior q.gaps.short (moved (q.vals f) x y) z := by
    apply total_congr
    intro i h
    rw [g.mask x y h]
  have ne (x y z) : prior q.gaps.near (moved q.view x y) z =
      prior q.gaps.near (moved (q.vals f) x y) z := by
    apply total_congr
    intro i h
    rw [g.mask x y (g.cut.sub h)]
  simp only [P,plan,Plan.assigned,stamp,Window.number,flat,start,eq,ne]
  rfl

theorem Good.cell (h : q.P.Active k) :
    Minima.Exact q.localSheet q.corrections.out (q.vals f) q.subquery k :=
  table_spec g.left q.subquery h.1 (q.cuts.fits _ _)

end Diameter.Cuts.Frame.Heavy
