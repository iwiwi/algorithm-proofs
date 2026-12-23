module
public import Two.Frontier.Books

@[expose] public section
namespace Two.Label.Shelf
open Machine Cell

def dressCost (h n : Nat) := 1+3*((h+1)*n)
theorem dress_split {h n a b : Nat} (r : 0<h) (k : 0<n) (p : n=a+b) :
    n+1+dressCost (h-1) a+dressCost (h-1) b ≤ dressCost h n := by
  unfold dressCost
  rw [Nat.sub_add_cancel r,Nat.succ_mul h,p,Nat.mul_add h]
  omega

theorem dress_adjust {I : Type} {D : Context I} {m h n : I → Nat} (z : ∀ i, 1≤m i)
    (a : Poly D h) (b : Budget D m n) : Budget D m (fun i => dressCost (h i) (n i)) 1 := by
  obtain ⟨k,hk⟩ := b
  apply Budget.enough ((Poly.const D 1).add (((Poly.fixed D 3).mul
    (a.add (.const D 1))).mul (.fixed D k)))
  intro i
  have t := hk i
  rw [Nat.pow_zero,Nat.mul_one] at t
  change 1+3*((h i+1)*n i) ≤ (1+3*(h i+1)*k)*m i
  rw [Nat.add_mul 1,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_assoc 3,Nat.mul_assoc (h i+1)]
  exact Nat.add_le_add (z i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ t))

structure Dress where
  l : List Ticket
  h : Nat
  cap : Nat
  enough : h+bits l.length+2 ≤ cap
  small : Small l

namespace Dress

def ctx : Context Dress where
  input i := pair (num i.h) (pair (num i.l.length) (serial Ticket.cell i.l))
  size i := i.cap
  ample i := by have := i.enough; omega

def more (i : Dress) := 0<i.h ∧ 0<i.l.length

def result (i : Dress) := (balance i.h i.l).bytes

def child (i : Dress) (l : List Ticket) (p : l.Sublist i.l) : Dress :=
  ⟨l,i.h-1,i.cap,by
    have : bits l.length ≤ bits i.l.length := bits_mono (by simp; exact p.length_le)
    have := i.enough; omega,fun t m => i.small t (p.subset m)⟩

def left (i : Subtype more) := i.val.child (i.val.l.take (i.val.l.length/2)) (List.take_sublist ..)
def right (i : Subtype more) := i.val.child (i.val.l.drop (i.val.l.length/2)) (List.drop_sublist ..)

def len : Word 0 ctx (fun i => i.l.length) :=
  ⟨(Fast.input ctx).right.left,Short.toShort (fun i => by
    change bits i.l.length ≤ i.cap; have := i.enough; omega)⟩

def level : Word 0 ctx (fun i => i.h) :=
  ⟨(Fast.input ctx).left,Short.nat ((Poly.size ctx).mono (by
    intro i; change i.h ≤ i.cap; have := i.enough; omega))⟩

def list : Fast 0 ctx (fun i => serial Ticket.cell i.l) := (Fast.input ctx).right.right

def base : Work 0 (ctx.reject more) (fun i => dressCost i.val.h i.val.l.length)
    (fun i => i.val.result) := by
  have k := Access.reject ctx more
  have p := list.atCtx k
  have stream : Stream 0 (ctx.reject more) (fun i => i.val.l.length+1) (fun i => i.val.l)
      (fun _ => Ticket.cell) :=
    ⟨p.weaken (fun _ => Nat.succ_pos _),Budget.le (fun _ => Nat.le_succ _)⟩
  have hi := readPeak stream (fun i => i.val.small)
  have allPages : Work 0 (ctx.reject more) (fun i => i.val.l.length+1)
      (fun i => (Rope.page i.val.l).bytes) :=
    ((Word.int _ 0).read.weaken hi.pos).both (hi.both
      (((Fast.nil _).both p).weaken hi.pos))
  refine ((make_frame (len.atCtx k) (make_top p) ((Fast.nil _).both p) allPages).weaken ?_).eq ?_
  · intro i
    rw [dressCost,Nat.succ_mul i.val.h]
    omega
  intro i
  by_cases e : i.val.h=0
  · rw [result,e,balance,bytes]
  have z := Nat.eq_zero_of_not_pos (fun h => i.property ⟨Nat.pos_of_ne_zero e,h⟩)
  rw [result,vacant (by rw [balanced_count]; exact z),List.length_eq_zero_iff.mp z]
  rfl

theorem branch (i : Subtype more) :
    i.val.result=frame i.val.l.length (top i.val.l) (pair (left i).result (right i).result)
      (fork (balance (left i).h (left i).l)
        (balance (right i).h (right i).l)).packed.bytes := by
  have u : balance i.val.h i.val.l = fork
      (balance (left i).h (left i).l) (balance (right i).h (right i).l) := by
    conv => lhs; rw [← Nat.sub_add_cancel i.property.1,balance]
    rfl
  rw [result,format,balanced_items,balanced_count,u]
  rfl

def algo : Work 1 ctx (fun i => dressCost i.h i.l.length) result := by
  have t : Test 0 ctx more :=
    ((Word.ltNat (n:=fun _ => 0) (Word.int _ 0) level).and
      (Word.ltNat (n:=fun _ => 0) (Word.int _ 0) len))
  apply Work.fork (t.raiseTo 1) left right (fun _ => rfl) (fun _ => rfl) (fun i => i.val.l.length+1)
    (fun i => dress_split i.property.1 i.property.2 (by simp [left,right,child]; omega)) (base.raiseTo 1)
  · have a := Access.keep ctx more
    have x := len.atCtx a
    have p := (level.atCtx a).natSub (m:=fun _ => 1) (Word.int _ 1)
    have y : Stream 0 (ctx.keep more) (fun i => i.val.l.length+1) (fun i => i.val.l)
        (fun _ => Ticket.cell) :=
      ⟨(list.atCtx a).weaken (fun _ => Nat.succ_pos _),Budget.le (fun _ => Nat.le_succ _)⟩
    have q := y.parts x.small (x.natDiv (m:=fun _ => 2) (Word.int _ 2))
    have u := q.1.length (x.small.mono (fun j => by simp [Nat.min_le_right]))
    have v := q.2.length (x.small.mono (fun j => by simp))
    have f := p.read.weaken y.read.pos
    exact ((f.both (u.both q.1.read)).both (f.both (v.both q.2.read))).raiseTo 1
  · have r := Access.plus (ctx.keep more) (fun j => pair (left j).result (right j).result)
    have k := (Access.keep ctx more).comp r
    have q := Fast.last (d:=0) (ctx.keep more) (fun j : Subtype more => pair (left j).result (right j).result)
    have lengthBound (f : Subtype more → Dress) (e : ∀ j, (f j).cap=j.val.cap) :
        Short ((ctx.keep more).plus (fun j => pair (left j).result (right j).result))
          (fun j => (balance (f j).h (f j).l).count) := by
      apply Short.toShort
      intro j
      rw [balanced_count]
      change bits (f j).l.length ≤ j.val.cap
      have := (f j).enough
      rw [←e]
      omega
    have rankBound (f : Subtype more → Dress) (e : ∀ j, (f j).cap=j.val.cap) :
        Poly ((ctx.keep more).plus (fun j => pair (left j).result (right j).result))
          (fun j => (balance (f j).h (f j).l).packed.rank) := by
      apply (Poly.size _).mono
      intro j
      change _ ≤ j.val.cap
      have := (f j).enough
      rw [←e]
      exact Nat.le_trans (pack_balance _ _) (by omega)
    have a := combinePacked (a:=fun j => balance (left j).h (left j).l)
      (b:=fun j => balance (right j).h (right j).l) q.left q.right
      (lengthBound left (fun _ => rfl)) (lengthBound right (fun _ => rfl))
      (rankBound left (fun _ => rfl)) (rankBound right (fun _ => rfl))
    exact ((make_frame ((len.atCtx k).raiseTo 1) ((make_top (list.atCtx k)).raiseTo 1)
      (q.raiseTo 1) a).eq (fun i => (branch i).symm)).weaken (fun _ => Nat.succ_pos _)

end Dress

def build {I : Type} {D : Context I} {m h : I → Nat} {l : I → List Ticket}
    (lv : Word 2 D (fun i => h i)) (a : Poly D h)
    (b : Short D (fun i => (l i).length)) (e : Stream 2 D m l (fun _ => Ticket.cell))
    (small : ∀ i, Small (l i)) :
    Work 2 D m (fun i => (balance (h i) (l i)).bytes) := by
  apply ((lv.read.weaken e.read.pos).both ((e.length b).both e.read)).save 1
  intro E r x
  have p := Dress.algo.fromContext (E:=E) (fun i => ⟨l i,h i,_,Nat.le_refl _,small i⟩) x
    (((a.add b).add (Poly.const D 2)).atCtx r)
  exact p.spend (dress_adjust e.read.pos (a.atCtx r) (e.size.atCtx r))

end Two.Label.Shelf
