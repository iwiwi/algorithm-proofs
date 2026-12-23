module
public import Two.Frontier.BindingsEdit

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

def visits (s : Shelf) (u : Mark) := ¬s.bottom ∧ (s.select u.tag.key).fits u

def Result.extend (s : Shelf) (u : Mark) (p : Result) : Result :=
  ⟨s.glue u.tag.key p.tree,p.affected,p.fee+1⟩

theorem stop_step {s : Shelf} {u : Mark} (h : ¬s.visits u) :
    step u s=pack u s := by
  cases s with
  | tray => rfl
  | fork a b =>
    have n : ¬(select (fork a b) u.tag.key).fits u := fun k => h ⟨by simp [bottom,height],k⟩
    simp only [select,first,second] at n
    rw [step]
    split <;> simp_all

theorem down_step {s : Shelf} {u : Mark} (h : s.visits u) :
    step u s=(step u (s.select u.tag.key)).extend s u := by
  cases s with
  | tray => exact False.elim (h.1 rfl)
  | fork a b =>
    have n := h.2
    simp only [select,first,second] at n
    simp only [step,Result.extend,select,glue,first,second]
    split <;> simp_all [Result.onLeft,Result.onRight]

def View.visits {I : Type} {D : Context I} {s : I → Shelf} {u : I → Mark}
    (v : View 0 D s) (w : Marker 0 D u) :
    Test 1 D (fun i => (s i).visits (u i)) := by
  apply SealTest (v.stop.raiseTo 1)
  · intro J E e r k; exact never E (fun j y => y.1 (k j))
  · intro J E e r k
    exact (((v.atCtx r).select (w.key.atCtx r) k).fits (w.atCtx r)).iff
      (fun j => ⟨fun h => ⟨k j,h⟩,fun h => h.2⟩)

structure Revision where
  s : Shelf
  u : Mark
  con : s.Good
  small : u.tag.role<3
  fresh : u.fresh s.items
  fits : s.fits u
  cap : Nat
  enough : s.height+2 ≤ cap

namespace Revision

def ctx : Context Revision where
  input i := pair i.u.cell (pair (num i.s.height) i.s.bytes)
  size i := i.cap
  ample i := by have := i.enough; omega

def more (i : Revision) := i.s.visits i.u
def price (i : Revision) := (step i.u i.s).fee
def ans (i : Revision) := (step i.u i.s).cell

def view : View 0 ctx Revision.s := by
  have u : Poly ctx (fun i => i.s.height) := (Poly.size ctx).mono (fun i => by
    change i.s.height≤i.cap; have := i.enough; omega)
  exact ⟨Revision.con,⟨(Fast.input ctx).right.left,Short.nat u⟩,u,(Fast.input ctx).right.right⟩

def tag : Marker 0 ctx Revision.u := ⟨(Fast.input ctx).left,Revision.small⟩

def child (i : Subtype more) : Revision :=
  let p := select_props i.val.con i.property.1 i.val.u.tag.key
  ⟨i.val.s.select i.val.u.tag.key,i.val.u,p.1,i.val.small,
    fun h t m => i.val.fresh h t (p.2.2 m),i.property.2,i.val.cap,by
      rw [p.2.1]; have := i.val.enough; omega⟩

theorem ok (i : Revision) : Correct i.u i.s (step i.u i.s) :=
  step_correct i.con i.small i.fresh i.fits

def algo : Work 2 ctx price ans := by
  apply Work.path (p:=more) ((view.visits tag).raiseTo 2) child (fun _ => rfl) (fun _ => 1)
  · intro i; rw [price,price,down_step i.property,Result.extend]; exact Nat.le_of_eq (Nat.add_comm ..)
  · have r := Access.reject ctx more
    have a (i : Subtype (fun i => ¬more i)) :
        step i.val.u i.val.s=pack i.val.u i.val.s := stop_step i.property
    exact (((view.atCtx r).pack (tag.atCtx r)).eq
      (b:=fun i => i.val.ans) (fun i => by rw [ans,a])).weaken (n:=fun i => i.val.price)
      (fun i => by rw [price,a]; exact Nat.le_refl _)
  · have r := Access.keep ctx more
    have b := (view.atCtx r).select (tag.key.atCtx r) (fun i => i.property.1)
    exact ((tag.read.atCtx r).both (b.level.read.both b.read)).raiseTo 2
  · let E := (ctx.keep more).plus (fun i => (child i).ans)
    have r := (Access.keep ctx more).comp (Access.plus _ (fun i => (child i).ans))
    have x : Fast 0 E (fun i => (child i).ans) := Fast.last _ _
    unfold ans Result.cell at x
    have b := (view.atCtx r).select (tag.key.atCtx r) (fun i => i.property.1)
    have y : View 0 E (fun i => (step (child i).u (child i).s).tree) := by
      refine ⟨fun i => (ok (child i)).good,?_,?_,x.left⟩
      · exact b.level.eq (fun i => by rw [(ok (child i)).height]; rfl)
      · exact b.small.mono (fun i => by rw [(ok (child i)).height]; exact Nat.le_refl _)
    refine ((((view.atCtx r).glue (tag.key.atCtx r) (fun i => i.property.1) y).both (x.right.raiseTo 1)).raiseTo 2).eq ?_
    intro i; rw [ans,down_step i.property]; rfl

end Revision

def View.step {I : Type} {D : Context I} {s : I → Shelf} {u : I → Mark}
    (v : View 1 D s) (w : Marker 2 D u) (f : ∀ i, (u i).fresh (s i).items)
    (g : ∀ i, (s i).fits (u i)) :
    Work 2 D (fun i => (step (u i) (s i)).fee) (fun i => (step (u i) (s i)).cell) :=
  Revision.algo.fromContext (E:=D) (fun i =>
    ⟨s i,u i,v.good i,w.small i,f i,g i,_,Nat.le_refl _⟩)
    (w.read.both ((v.level.read.both v.read).raiseTo 2)) (v.small.add (.const D 2))

end Two.Label.Shelf
