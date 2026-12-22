module
public import Planar.SInitial

@[expose] public section

namespace Planar.SCPU
open Target QCircuit QCircuit.Layout QPiece QOrder Cell

namespace Board
variable (b : Board) (l : 12 ≤ b.p.h)

noncomputable def drainage :=
  b.net.dual.breadth (fun _ => True) b.net.dual.everything (b.p.face (b.first l))

noncomputable def draw (fee : Nat) : Drawing :=
  ⟨b,b.d.key,rfl,2*b.p.h+1,b.p.h,Code.make b.p.G (b.drainage l)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 b.p.faces)) b.p.h,fee⟩

end Board

namespace Ctx
variable {I : Type} {G : Ctx I} {v : I → Net} {b : I → Board} {a : ∀ i, (v i).A.Tree}
    {e : ∀ i, (v i).D} {n fee : I → Nat}

theorem TreeRead.drain (t : G.TreeRead v a) (q : ∀ i, Index (v i).V (n i))
    (m : G.Idx (fun i => (v i).d.key (e i))) :
    G.Num (fun i => (a i).drain (q i) (e i)) := by
  let p i x := (a i).Up (e i) ∧ (a i).Under ((v i).A.vertex (e i)) x
  let r i x := (a i).Up ((v i).A.rev (e i)) ∧ (a i).Under ((v i).A.End (e i)) x
  have h := t.net.v.access
  have z := t.pull h
  have k := m.pull h
  have u := t.net.v.count q p ((z.up k).and (z.under (z.net.vertex k) t.net.v.idx))
  have w := t.net.v.count q r ((z.up (z.net.rev k)).and (z.under (z.net.dest k) t.net.v.idx))
  apply (u.int.sub w.int).same
  intro i
  unfold Tree.drain Tree.current
  rw [add_sub,count_light,count_light]

theorem Ribbon.drainage (t : G.Ribbon b) (l : ∀ i, 12 ≤ (b i).p.h) :
    G.TreeRead (fun i => (b i).net.dual) (fun i => (b i).drainage (l i)) :=
  Network.tree (b:=fun i => (b i).net.dual) (r:=fun i => (b i).p.face ((b i).first (l i))) t.net.dual (t.net.face (t.first l))

theorem Ribbon.draw (t : G.Ribbon b) (l : ∀ i, 12 ≤ (b i).p.h) (u : G.Idx fee) :
    G.Drawn (fun i => (b i).draw (l i) (fee i)) := by
  refine ⟨t,t.h.timesTwoPlus,t.h,u,?_⟩
  intro J H f x h m
  have z := TreeRead.drain (v:=fun j => (b (f j)).net.dual) (e:=x) ((t.drainage l).pull h) (fun j => (b (f j)).p.G.faces) m
  exact (((t.h.timesTwoPlus.pull h).int).add z).natural

end Ctx

variable {D E : Nat}
namespace Problem
variable (a : Problem D E)

theorem size : 12 ≤ a.board.p.h := by
  obtain ⟨d,_⟩ := a.ok.2.2.1 ⟨0,by have := a.two;omega⟩
  have := d.1.isLt
  change 12 ≤ 54*(a.m+a.k)
  omega

noncomputable def drawing := a.board.draw a.size a.fee
noncomputable def site := a.drawing.site

theorem bounded {w : Weights a.m} (l : a.legal w) : a.site.legal (a.prices w) := a.costs w l

theorem change (w : Weights a.m) (e : Fin a.m) (v : Nat) :
    a.prices (set w e v) = a.site.change (a.prices w) (a.wire e) v := by
  rw [a.assign]
  funext x
  simp only [Site.change,set]
  by_cases t : x = a.wire e
  · simp [t]
    exact fun c => False.elim (c rfl)
  · simp [t]
    exact fun c => False.elim (t c)

end Problem

namespace Ctx
variable {I : Type} {G : Ctx I} {a : I → Problem D E}
    {w : ∀ i, Weights (a i).m}

theorem Given.drawn (g : G.Given a w) : G.Drawn (fun i => (a i).drawing) :=
  g.ribbon.draw (fun i => (a i).size) g.fee

theorem Given.raw (g : G.Given a w) : G.Fast (fun i => (a i).site.raw ((a i).prices (w i))) :=
  g.prices.tab g.ribbon.net.d

end Ctx
end Planar.SCPU
