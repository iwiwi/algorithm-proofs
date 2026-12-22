module
public import Reach.DepthCanvas

@[expose] public section

/-! Each tree edge is the unique crossing of a descendant cut in the forest map. All non-tree darts are fixed in this map. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

namespace View
variable (g : View A E)
include g

theorem enters (h : child A x y) (w : forestG A u v)
    (p : ¬anc A y u) (q : anc A y v) : u=x ∧ v=y := by
  rcases w with w|w
  · by_cases n : y=v
    · subst v; exact ⟨w.2.1.symm.trans h.2.1,rfl⟩
    have k := (g.climb q n).1
    rw [w.2.1] at k
    contradiction
  exact False.elim (p (g.trans q (g.parent_edge w).1))

end View

namespace Canvas
variable (m : Canvas A E r) (g : View A E) {i j : m.X}
def above (m : Canvas A E r) (x : Nat) (i : m.X) := anc A x (m.p i)

theorem leaves (g : View A E) (h : child A (m.p i) (m.toV i)) :
    ¬m.above (m.toV i) i :=
  fun t => h.2.2 (g.antisymm (g.parent_edge h).1 t)

theorem inside (g : View A E) (h : child A (m.p i) (m.toV i)) :
    m.above (m.toV i) (m.cut.t i) := by
  rw [m.cut_on (.inl h)]
  exact g.refl h.1

theorem enter_eq (g : View A E) (h : child A (m.p i) (m.toV i))
    (p : ¬m.above (m.toV i) j) (q : m.above (m.toV i) (m.cut.t j)) : j=i := by
  have n : m.cut.t j ≠ j := fun e => p (e ▸ q)
  have t := (m.on_iff _).mp n
  rw [m.cut_on t] at q
  obtain ⟨u,v⟩ := g.enters h t p q
  exact m.simple _ _ u v

theorem keep (g : View A E) (h : child A (m.p i) (m.toV i))
    (j : m.X) (p : j ≠ i) (q : j ≠ m.cut.t i) :
    m.above (m.toV i) (m.cut.t j) ↔ m.above (m.toV i) j := by
  constructor
  · intro v
    exact Classical.byContradiction fun w => p (m.enter_eq g h w v)
  intro v
  apply Classical.byContradiction
  intro w
  have e := m.enter_eq g h w (by rw [m.cut.inv]; exact v)
  exact q ((m.cut.inv j).symm.trans (congrArg _ e))

theorem divide (g : View A E) (h : child A (m.p i) (m.toV i)) :
    Chords.Divide m.cut i (fun j => ¬m.above (m.toV i) j) :=
  ⟨m.leaves g h,fun t => t (m.inside g h),
    fun j => by rw [above,m.cut_spot.next]; rfl,
    fun j p q => not_congr (m.keep g h j p q)⟩

theorem division (g : View A E) : Chords.Forest m.cut := by
  intro i v
  have k := (m.on_iff _).mp v
  rcases k with h|h
  · exact ⟨_,m.divide g h⟩
  have t : child A (m.p (m.s.t i)) (m.toV (m.s.t i)) := by rw [m.opposite]; exact h
  let P := m.above (m.p i)
  have d : Chords.Divide m.cut (m.cut.t i) (fun j => ¬P j) := by
    rw [m.cut_on (.inr h)]
    unfold P
    have b := m.divide g t
    rw [m.opposite] at b
    exact b
  refine ⟨P,g.refl h.1,d.out,fun j => ?_,?_⟩
  · unfold P above; rw [m.cut_spot.next]
  intro j p q
  have k := d.away j q (by rw [m.cut.inv]; exact p)
  simpa using not_congr k

theorem tour (g : View A E) (i j : m.X) : Orbit m.cut.face i j :=
  ((m.division g).one _ _).mpr (m.connected g _ _)

end Canvas

end Reach.DF
