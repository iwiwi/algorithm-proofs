module
public import Two.Frontier.Bindings

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

structure Box where
  s : Shelf
  g : s.Good
  cap : Nat
  enough : s.height+2 ≤ cap

namespace Box

def ctx : Context Box where
  input i := pair (num i.s.height) i.s.bytes
  size i := i.cap
  ample i := by have := i.enough; omega

def more (i : Box) := ¬i.s.bottom ∧ 0<i.s.count
def result (i : Box) := serial Ticket.cell i.s.items
def price (i : Box) := dressCost i.s.height i.s.count

def view : View 0 ctx Box.s := by
  have u : Poly ctx (fun i => i.s.height) := (Poly.size ctx).mono (fun i => by
    change i.s.height≤i.cap; have := i.enough; omega)
  exact ⟨Box.g,⟨(Fast.input ctx).left,Short.nat u⟩,u,(Fast.input ctx).right⟩

def left (i : Subtype more) : Box :=
  ⟨i.val.s.first,(parts i.val.g i.property.1).1,i.val.cap,by
    rw [(parts i.val.g i.property.1).2.2.1]; have := i.val.enough; omega⟩

def right (i : Subtype more) : Box :=
  ⟨i.val.s.second,(parts i.val.g i.property.1).2.1,i.val.cap,by
    rw [(parts i.val.g i.property.1).2.2.2.1]; have := i.val.enough; omega⟩

theorem price_split (i : Subtype more) :
    i.val.s.count+1 + (left i).price + (right i).price ≤ i.val.price := by
  have u := parts i.val.g i.property.1
  simp only [price,left,right,u.2.2.1,u.2.2.2.1]
  exact dress_split (Nat.pos_of_ne_zero i.property.1) i.property.2 u.2.2.2.2.2

def dump : Work 0 ctx price result := by
  have t : Test 0 ctx more :=
    view.stop.neg.and (Word.ltNat (n:=fun _ => 0) (Word.int _ 0) view.len)
  apply Work.fork t left right (fun _ => rfl) (fun _ => rfl)
    (fun i => i.val.s.count+1) price_split
  · have v := view.atCtx (Access.reject ctx more)
    apply v.stop.choose
    · intro J E e r h; exact ((v.atCtx r).leaf h).weaken (fun _ => Nat.le_add_right 1 _)
    · intro J E e r h
      refine ((Fast.nil E).eq ?_).weaken (fun _ => Nat.le_add_right 1 _)
      intro j
      have u : (e j).val.s.count=0 :=
        Nat.eq_zero_of_not_pos (fun g => (e j).property ⟨h j,g⟩)
      rw [result,List.length_eq_zero_iff.mp u]
      rfl
  · have v := view.atCtx (Access.keep ctx more)
    obtain ⟨x,y⟩ := v.fork (fun j => j.property.1)
    exact ((x.level.read.both x.read).both (y.level.read.both y.read)).weaken (fun _ => Nat.succ_pos _)
  · let E := (ctx.keep more).plus (fun i => pair (left i).result (right i).result)
    have y : Fast 0 E (fun i => pair (left i).result (right i).result) := Fast.last _ _
    have a : Stream 0 E (fun i => i.val.s.count+1) (fun i => (left i).s.items)
        (fun _ => Ticket.cell) :=
      ⟨y.left.weaken (fun _ => Nat.succ_pos _),Budget.le (fun i => by
        change i.val.s.first.count ≤ _
        rw [(parts i.val.g i.property.1).2.2.2.2.2]; omega)⟩
    have b : Stream 0 E (fun i => i.val.s.count+1) (fun i => (right i).s.items)
        (fun _ => Ticket.cell) :=
      ⟨y.right.weaken (fun _ => Nat.succ_pos _),Budget.le (fun i => by
        change i.val.s.second.count ≤ _
        rw [(parts i.val.g i.property.1).2.2.2.2.2]; omega)⟩
    refine (a.cat b).read.eq ?_
    intro i
    unfold result
    conv => rhs; rw [above i.property.1,items]
    rfl

end Box

def View.dump {δ : Nat} {I : Type} {D : Context I} {m : I → Nat} {s : I → Shelf}
    (v : View δ D s) (a : Budget D m (fun i => (s i).count)) (p : ∀ i, 1 ≤ m i) :
    Stream (δ+1) D m (fun i => (s i).items) (fun _ => Ticket.cell) := by
  refine ⟨?_,a⟩
  have w := (Box.dump.raiseTo δ (Nat.zero_le _)).fromContext (E:=D) (fun i => ⟨s i,v.good i,_,Nat.le_refl _⟩)
    (v.level.read.both v.read) (v.small.add (.const D 2))
  exact w.spend (dress_adjust p v.small a)

end Two.Label.Shelf
