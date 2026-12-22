module
public import Planar.SStamp

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece QFast
open scoped Classical

namespace Pane
variable (b : Pane)
def platesAt := Vector.pack (Rect.store (fun _ => 0) b.a.v) b.plates
def binder := pair b.platesAt b.positions

theorem edge_in {z} (m : z ∈ b.plates) {x y} (r : x ∈ z.row) (c : y ∈ z.col) :
    b.p.active x ∧ b.p.active y :=
  let h := b.marked.member m r c
  ⟨(b.a.active _).mp h.1,(b.a.active _).mp h.2⟩

theorem not_empty {i} (h : i < b.book.count) : b.a.marks ≠ [] := by
  rw [catalog_size] at h
  have a := List.getElem_mem (l:=b.plates) h
  obtain ⟨u,v⟩ := (b.marked.ok _ a).2
  exact List.ne_nil_of_mem (b.marked.member a (List.getElem_mem u) (List.getElem_mem v)).1

theorem head_eq (h : b.a.marks ≠ []) : b.a.marks.head h = b.origin := by
  unfold origin;generalize b.a.marks = l at *;cases l
  · contradiction
  · rfl

theorem many : b.a.marks.length ≤ b.p.h := by
  rw [←b.p.G.vertices.count_list b.a.unique b.a.active]
  exact Nat.le_trans b.p.visible b.p.mark_bound
end Pane

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {b : I → Pane}

structure Printed (G : Ctx I) (b : I → Pane) : Prop where
  window : G.Window b
  plain : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (b i).a.marks)

theorem Printed.pull (u : G.Printed b) (h : Access G H f) : H.Printed (fun j => b (f j)) :=
  ⟨u.window.pull h,u.plain.pull h⟩

theorem Printed.marks (u : G.Printed b) :
    G.Roster (A:=fun i => (b i).p.V) (fun i => (b i).a.v) (fun i => (b i).a.marks) :=
  ⟨u.window.survey.name,u.plain⟩

theorem Printed.plot (u : G.Printed b) :
    G.PanePlot b (fun _ => 0) (fun i => (b i).plates) (fun i => (b i).a.marks) :=
  u.window.tiling (L:=fun i => (b i).a.marks) (Idx.const _ 0) u.plain
    (fun i x => ((b i).a.active x).mp)

theorem Printed.total (u : G.Printed b) : G.Count (fun i => (b i).a.marks.length) :=
  u.window.survey.h.2.mono (fun _ => Pane.many _)

theorem Printed.build (u : G.Printed b) :
    G.Bound (fun i => build (b i).book) (fun i => (b i).a.marks.length) :=
  (u.plot.cards.add u.plot.dim).shrink
    (by intro i;rw [Ctx.build,Pane.catalog_size,Pane.key_count];exact Nat.le_refl _)

theorem Printed.plates (u : G.Printed b) :
    G.Paid (fun i => (b i).platesAt) (fun i => (b i).a.marks.length) := by
  apply u.plot.write.bind
  let K := G.extend (fun i => seq (Rect.raw (fun _ => 0) (b i).a.v) (b i).plates)
  have h : Access G K id := (Access.refl _).ext
  let code i := Rect.store (fun _ => 0) (b i).a.v (T:=Unit)
  have v := rectangles (g:=fun _ _ => 0) (T:=fun _ => Unit) (A:=fun i => (b i).p.V)
    (e:=fun i => (b i).a.v) (R:=fun i => (b i).plates)
    (G:=K) K.here.right (u.plot.dim.count u.total)
  apply (v.weaken ((u.plot.cards.add u.plot.dim).pull h)).bind
  let U := K.extend (fun i => seq (code i) (b i).plates)
  exact (pack (A:=fun i => Rect Unit (b i).p.V) (L:=fun i => (b i).plates) (code:=code)
    U.here.right (u.plot.cards.count u.total)).weaken u.plot.cards

theorem Printed.entries (u : G.Printed b) :
    G.Entries (T:=fun _ => Unit) (A:=fun i => (b i).p.V) (fun _ _ => 0)
      (fun i => (b i).a.v) (fun i => (b i).plates) (fun i _ => (b i).cost) :=
  fun ⦃_ _ f _ x y⦄ z m l r _ => u.window.price (x:=x) (y:=y) z
    (fun j => ((b (f j)).edge_in (m j) (l j) (r j)).1)
    (fun j => ((b (f j)).edge_in (m j) (l j) (r j)).2)

theorem Printed.catalog (u : G.Printed b) (v : G.Fast (fun i => (b i).platesAt)) :
    G.Catalog (A:=fun i => (b i).p.V) (fun i => (b i).a.v) (fun i => (b i).book) := by
  have c := u.build.count u.total
  refine ⟨⟨v.left.same (fun i => congrArg nat (b i).catalog_size.symm),c.mono
    (fun _ => Nat.le_add_right ..)⟩,c.mono (fun _ => Nat.le_add_left ..),
    fun _ _ => Rect.quiet,fun i => ⟨_,tall ((b i).marked.cover.rep _) (Nat.le_refl _)⟩,?_⟩
  intro J H f j z k h
  have y := u.pull z
  have t := y.marks.head (fun l => (b (f l)).not_empty (h l))
  have o := t.same (fun l => congrArg (b (f l)).a.v ((b (f l)).head_eq _))
  have a : H.Shelves (T:=fun _ => Unit) (A:=fun l => (b (f l)).p.V) (fun _ _ => 0)
      (fun l => (b (f l)).a.v) (fun l => (b (f l)).plates) (fun l _ => (b (f l)).cost)
      (fun l => (b (f l)).origin) (fun _ => []) (fun _ _ => none) :=
    ⟨Codes.unit _,y.window.survey.name,o,y.plot.dim.count y.total,
      ⟨v.pull z,y.plot.cards.count y.total⟩,⟨(Idx.const _ 0).1.pair H.null,Count.const _ 0⟩,
      ⟨_,Count.const _ 0,fun _ _ m => False.elim (List.not_mem_nil m)⟩,y.entries⟩
  exact a.page k h

theorem Printed.binder (u : G.Printed b) :
    G.Paid (fun i => (b i).binder) (fun i => (b i).a.marks.length) := by
  apply u.plates.bind
  let K := G.extend (fun i => (b i).platesAt)
  have h : Access G K id := (Access.refl _).ext
  have v := u.pull h
  exact (K.here.right.paid _).pair ((v.catalog K.here.right).dir.weaken v.build)

theorem Printed.fanout (u : G.Printed b) : G.Small (fun i => (b i).fanout) :=
  (((Small.const _ 12).mul (u.window.survey.h.2.log.add (Small.const _ 2))).mul
    u.window.survey.small).mul u.window.survey.small

end Ctx
end Planar.SCPU
