module
public import Two.Frontier.CombineSort

@[expose] public section

namespace Two.Label

open Machine Cell

/-! Sorting the tickets is implemented by the fork program below,
including both passes over each half and the merge of the results. -/

structure Sorting where
  l : List Ticket
  cap : Nat
  enough : 2 + bits l.length ≤ cap
  small : Small l

namespace Sorting

def ctx : Context Sorting where
  input i := pair (num i.l.length) (serial Ticket.cell i.l)
  size i := i.cap
  ample i := by have := i.enough; omega

def n (i : Sorting) := i.l.length
def half (i : Sorting) := (i.n+1)/2
def more (i : Sorting) := 1 < i.n
def total (i : Sorting) := height 0 (i.n-1 : Int) * (3*i.n) + 1
def ans (i : Sorting) := serial Ticket.cell (i.l.mergeSort priority)

def part (i : Sorting) (r : List Ticket) (e : List.Sublist r i.l) : Sorting :=
  ⟨r,i.cap,by
    have : bits r.length ≤ bits i.l.length := bits_mono (by simp; exact e.length_le)
    have := i.enough; omega,i.small.sub e⟩

def left (i : Subtype more) := i.val.part (i.val.l.take i.val.half) (List.take_sublist ..)
def right (i : Subtype more) := i.val.part (i.val.l.drop i.val.half) (List.drop_sublist ..)

theorem lens (i : Subtype more) :
    (left i).n = (i.val.n+1) / 2 ∧ (right i).n = i.val.n - (i.val.n+1) / 2 := by
  simp [left,right,part,n,half]; omega

theorem cost (i : Subtype more) :
    i.val.n+1+(left i).total+(right i).total ≤ i.val.total := by
  have h : 1 < i.val.n := i.property
  obtain ⟨a,b⟩ := lens i
  have u := Nat.mul_le_mul_right (3*(left i).n)
    (height_drop (by omega : (0:Int) < i.val.n-1)
      (by omega : (0:Int) ≤ (left i).n-1) (by omega))
  have v := Nat.mul_le_mul_right (3*(right i).n)
    (height_drop (by omega : (0:Int) < i.val.n-1)
      (by omega : (0:Int) ≤ (right i).n-1) (by omega))
  rw [Nat.add_mul,Nat.one_mul] at u v
  have t := Nat.add_le_add u v
  rw [← Nat.mul_add, ← Nat.mul_add,show (left i).n+(right i).n=i.val.n by omega] at t
  unfold total
  omega

def len : Word 0 ctx (fun i => i.n) :=
  ⟨(Fast.input ctx).left,Short.toShort (fun i => by
    change bits i.l.length ≤ i.cap; have := i.enough; omega)⟩

def list : Stream 0 ctx (fun i => i.n+1) l (fun _ => Ticket.cell) :=
  ⟨(Fast.input ctx).right.weaken (fun _ => Nat.succ_pos _),
    .le (fun _ => Nat.le_succ _)⟩

def base : Work 0 (ctx.reject more) (fun i => i.val.total) (fun i => i.val.ans) := by
  have v : Fast 0 (ctx.reject more) (fun i => serial Ticket.cell i.val.l) :=
    (Fast.input (ctx.reject more)).right
  refine (v.weaken (fun _ => Nat.succ_pos _)).eq ?_
  intro i
  unfold ans
  have u : ¬ 1 < i.val.l.length := i.property
  generalize i.val.l = w at *
  cases w with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys => simp at u

def algo : Work 0 ctx total ans := by
  have t : Test 0 ctx more := Word.ltNat (n:=fun _ => 1) (Word.int _ 1) len
  refine Work.fork t left right (fun _ => rfl) (fun _ => rfl)
    (fun i => i.val.n+1) cost base ?_ ?_
  · have a := Access.keep ctx more
    have x := len.atCtx a
    have q := (list.atCtx a).parts x.small (x.succ.natDiv (m:=fun _ => 2) (Word.int _ 2))
    have u := q.1.length (x.small.mono (fun j => by simp [n,Nat.min_le_right]))
    have v := q.2.length (x.small.mono (fun j => by simp [n]))
    exact (u.both q.1.read).both (v.both q.2.read)
  · let out := fun i : Subtype more => pair (left i).ans (right i).ans
    have ht := Fast.last (d:=0) (ctx.keep more) out
    have r := mergeWork (a:=fun i => (left i).l.mergeSort priority)
      (b:=fun i => (right i).l.mergeSort priority)
      (fun i => (left i).small.sort) (fun i => (right i).small.sort) ht
      (m:=fun i => i.val.n + 1) (fun i => by
        simp only [List.length_mergeSort]; change (left i).n+(right i).n+1 ≤ _
        obtain ⟨a,b⟩ := lens i; omega)
    refine r.eq ?_
    intro i
    have w : i.val.l = (left i).l ++ (right i).l := (List.take_append_drop ..).symm
    obtain ⟨a,b⟩ := lens i
    unfold n at a b
    rw [ans,w,List.mergeSort_append _ _ (by omega) (by omega)]

end Sorting

def sortWork {δ : Nat} {I : Type} {D : Context I} {l : I → List Ticket} {m : I → Nat}
    (g : ∀ i, Small (l i)) (small : Short D (fun i => (l i).length))
    (v : Stream δ D m l (fun _ => Ticket.cell)) :
    Stream (δ+1) D m (fun i => (l i).mergeSort priority) (fun _ => Ticket.cell) := by
  refine ⟨?_,by simpa using v.size⟩
  let j := fun i => Sorting.mk (l i) _ (Nat.le_refl _) (g i)
  apply (((v.length small).both v.read).raiseTo _ (Nat.le_succ _)).bind
  have a := Access.plus D (fun i => pair (num (l i).length) (serial Ticket.cell (l i)))
  have w := Sorting.algo.adapt j (Fast.last D _) (((Poly.const D 2).add small).atCtx a)
  have z : Poly D (fun i => height 0 ((l i).length-1 : Int)) := by
    have b := small.sub (Short.int _ 1)
    exact (Poly.add b (Poly.const D 2)).mono (fun i => by
      unfold height bits; simp; split <;> omega)
  apply Work.raiseTo (d:=1) _ _ (by omega)
  apply Work.adjust (e:=(v.size.add (n:=fun _ => 1) (.le v.read.pos)).atCtx a)
  apply w.relax (((z.atCtx a).mul (Poly.fixed _ 3)).add (.const _ 1))
  intro i
  change Sorting.total (j i) ≤ (height 0 ((l i).length-1 : Int)*3+1) * ((l i).length+1)
  rw [Nat.add_mul (_*3) 1,Nat.one_mul,Nat.mul_assoc _ 3]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (Nat.succ_pos _)

end Two.Label
