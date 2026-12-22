module
public import Reach.DepthRoot

@[expose] public section

/-! A rotation with known endpoints, before imposing Euler equality. Its tree restriction retains the corners for every return. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

structure Canvas (A : State) (E : Wave.Arcs) (r : Nat) : Type 1 where
  X : Type
  [finite : Listed X]
  s : Rig X
  p : X → Nat
  spot : locates s p
  edge : ∀ i, localG A E r (p i) (p (s.t i))
  dart : ∀ {x y}, localG A E r x y → ∃ i, p i = x ∧ p (s.t i) = y
  simple : exactDarts s p

attribute [instance] Canvas.finite

def recordedCanvas (d : Drawing (localG A E r)) : Canvas A E r :=
  ⟨d.X,d.s,d.p,d.spot,d.edge,fun {_ _} h => by
    obtain ⟨i,_,t,w⟩ := (d.joins ..).mp h
    exact ⟨i,t,w⟩,d.simple⟩

namespace Canvas
variable (m : Canvas A E r)

def toV (i : m.X) := m.p (m.s.t i)
def atV (i : m.X) := m.p i
noncomputable def cut := mask m.s m.p (forest_both A)

theorem within (i : m.X) : anc A r (m.p i) := (m.edge i).1
theorem apart (i : m.X) : m.p i ≠ m.toV i := (m.edge i).2.2.2
theorem live (i : m.X) : m.s.t i ≠ i := fun e => m.apart i (congrArg m.p e.symm)
theorem opposite (i : m.X) : m.toV (m.s.t i) = m.p i := congrArg m.p (m.s.inv i)

theorem draws (x y : Nat) : localG A E r x y ↔ ink m.s m.p x y := by
  constructor
  · intro h
    obtain ⟨i,u,v⟩ := m.dart h
    exact ⟨_,m.live i,u,v⟩
  rintro ⟨i,_,rfl,rfl⟩
  exact m.edge i

theorem cut_spot : locates m.cut m.p := m.spot

theorem cut_on {i : m.X} (k : forestG A (m.p i) (m.toV i)) :
    m.cut.t i = m.s.t i := mask_on _ k

theorem cut_off {i : m.X} (k : ¬forestG A (m.p i) (m.toV i)) :
    m.cut.t i = i := mask_off _ k

theorem on_iff (i : m.X) : m.cut.t i ≠ i ↔ forestG A (m.p i) (m.toV i) :=
  ⟨fun h => Classical.byContradiction (fun k => h (m.cut_off k)),
    fun k => by rw [m.cut_on k]; exact m.live i⟩

theorem extension : Chords.Ext m.cut m.s :=
  ⟨rfl,fun {i} h => (m.cut_on ((m.on_iff i).mp h)).symm⟩

theorem cut_edge (g : View A E) (h : wood A r x y) : ink m.cut m.p x y := by
  obtain ⟨i,u,v⟩ := m.dart (g.wood_sub h)
  have t : forestG A (m.p i) (m.toV i) := by rw [u,show m.toV i=y from v]; exact h.2.2
  exact ⟨i,(m.on_iff i).mpr t,u,by rw [m.cut_on t]; exact v⟩

theorem connected (g : View A E) : m.cut.solid :=
  fun _ _ => linked_walk m.cut_spot (fun _ _ => m.cut_edge g)
    (g.wood_link (m.within _) (m.within _))

theorem solid (g : View A E) : m.s.solid :=
  fun _ _ => m.extension.group (m.connected g _ _)

def certified (g : View A E) (d : m.X) (p : m.s.planar) : Drawing (localG A E r) :=
  ⟨m.X,⟨d⟩,m.s,m.p,m.spot,m.draws,m.apart,m.simple,m.solid g,m.s.planar_flat p d⟩
end Canvas

end Reach.DF
