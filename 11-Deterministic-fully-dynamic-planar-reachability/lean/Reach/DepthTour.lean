module
public import Reach.DepthDivide

@[expose] public section

/-! Numbering the face of the forest from a root corner. Convert comparisons on abstract darts to comparisons of ordered endpoint pairs. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
namespace Canvas
variable (m : Canvas A E r) (g : View A E) {i j k d : m.X}

noncomputable def label (m : Canvas A E r) (k : m.X → Nat) (x y : Nat) :=
  open Classical in if h : localG A E r x y then k (m.dart h).choose else 0

theorem at_label (k : m.X → Nat) (i : m.X) :
    m.label k (m.p i) (m.toV i) = k i := by
  have h : localG A E r (m.p i) (m.toV i) := m.edge i
  rw [label,dite_eq_left h]
  exact congrArg k (m.simple _ _ (m.dart h).choose_spec.1 (m.dart h).choose_spec.2)

theorem root_dart (g : View A E) (h : Root A r) (z : m.X) : ∃ i, m.p i = r := by
  have w := m.within z
  by_cases n : r=m.p z
  · exact ⟨_,n.symm⟩
  obtain ⟨y,a,_⟩ := g.first w n
  obtain ⟨i,d,_⟩ := m.dart (g.wood_sub ⟨g.refl h.1,(g.parent_edge a).1,.inl a⟩)
  exact ⟨i,d⟩

structure Opened (m : Canvas A E r) (k : m.X → Nat) : Prop where
  rank : Chords.Linear m.cut.face k
  atRoot : ∃ i, m.p i = r ∧ k i=0

theorem open_at (g : View A E) (h : Root A r) (z : m.X) :
    ∃ k, m.Opened k := by
  obtain ⟨i,p⟩ := m.root_dart g h z
  obtain ⟨k,x,y⟩ := Chords.opens m.cut.face_inj (m.tour g) i
  exact ⟨_,x,i,p,y⟩

variable {m} {w : m.X → Nat}

theorem Opened.interval (u : m.Opened w) (g : View A E) (h : Root A r)
    (a : child A (m.p i) (m.toV i)) (j : m.X) :
    anc A (m.toV i) (m.p j) ↔ w i < w j ∧ w j ≤ w (m.s.t i) := by
  obtain ⟨z,t,b⟩ := u.atRoot
  have v : ¬¬m.above (m.toV i) z → False := by
    intro f
    have k := Classical.byContradiction f
    unfold above at k
    rw [t] at k
    have l := g.above_root h k
    have y := g.above_root h (l ▸ (g.parent_edge a).1)
    exact a.2.2 (y.trans l.symm)
  have d := ((m.divide g a).gate.order m.cut.face_inj u.rank b v).2 j
  rw [m.cut_on (.inl a)] at d
  simpa [above] using d

end Canvas

end Reach.DF
