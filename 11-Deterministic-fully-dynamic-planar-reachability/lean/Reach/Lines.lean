module
public import Reach.Traffic

@[expose] public section

/-! The same component result with an exact count of the visits
and volume charged by the repair. An untouched component can keep
the identical physical layout and entries at zero cost. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
open Naming Model

def rateStep (n : Nat) := (31*scale (6*n) 1) * (2400001*units (6*n) 2)

def spent (c : Component n) (v : c.Tree) (g : c.Alloc) (l : c.Saved v g)
    (bank : Cache) (work total : Nat) :=
  (∃ f seen vol, Repair bank l.info f seen vol ∧
    work = traffic f seen vol ∧ total = seen+vol) ∨
  (work = 0 ∧ total = 0 ∧ bank l.info.layout l.info.records)

omit [DecidableEq V] in
theorem do_work (d : Piece p z c.support ι η) (m : Managed p (1+4*radius (6*n)) z)
    (few : z.additions ≤ radius (6*n)) {v : c.Tree}
    (q : Component.Current p z c ι η v 31)
    (l : Component.Compatible c D scope old bank)
    {marks : List Nat} (mark : ∀ x, centers D x → x ∈ marks) :
    ∃ g, ∃ h : c.Saved v g, ∃ work total, c.Ready v g h 31 ∧ spent c v g h bank work total ∧
      work ≤ (edits old (c.shape v)+dirt marks (c.shape v))*rateStep n := by
  obtain ⟨g,r,a⟩ := l.places
  have j := c.location r
  have t := metered v q.valid q.top c.plane c.ordered c.loopless c.all c.regular (d.spans m)
    j.1 j.2 (d.current_width m few) c.order_size q.height l.library.1 mark a
  obtain ⟨R,tbl,f,seen,vol,eq,trace,bill,tall,nodes,space,query⟩ := t
  let h : c.Saved v g := ⟨R,tbl,eq,r,⟨_,q.valid⟩,q.top⟩
  rw [all_length] at nodes
  obtain ⟨rep,z⟩ := c.expand
  have size : 6*n ≤ 6*n := Nat.le_refl _
  refine ⟨_,h,_,_,⟨tall,by change tbl.nodes + 1 = _; omega,rescale size (by decide) space,
    rep,z.identity,?_⟩,.inl ⟨_,_,_,trace,rfl,rfl⟩,?_⟩
  · intro x y
    have u := query (rep x) (rep y)
    exact ⟨rescale size (by decide) u.1,u.2.trans (z.iff x y).symm⟩
  rw [mergeCount,VertexTree.display_depth,c.shape_eq] at bill
  have max := Nat.le_trans bill (Nat.mul_le_mul_right _ q.height)
  apply Nat.le_trans (trace.active (n:=6*n) (Nat.le_refl _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ max)
  unfold rateStep
  exact Nat.le_of_eq (by ac_rfl)

theorem payment {v : c.Tree} {g : c.Alloc} {l : c.Saved v g} {work total : Nat}
    (h : spent c v g l bank work total) :
    work ≤ total ∧ total ≤ work+1 ∧ total ≤ 2*l.info.payload+6*l.info.nodes := by
  rcases h with ⟨_,_,_,r,rfl,rfl⟩|⟨rfl,rfl,_⟩
  case inr => omega
  have := r.full
  exact ⟨r.account.1,r.account.2,by omega⟩

end Reach.Pairs
