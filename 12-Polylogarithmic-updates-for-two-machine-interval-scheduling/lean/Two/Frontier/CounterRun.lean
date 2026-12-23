module
public import Two.Frontier.Calendar

@[expose] public section
namespace Two.Machine
open Cell Calendar

def numbersN (l : List Nat) := serial (fun (x : Nat) => num x) l
def counter (l : List Nat) := pair (num l.length) (numbersN l)

structure Bump where
  x : Nat
  l : List Nat
  H : Nat
  hi : x+l.length ≤ H
  digits : ∀ i ∈ l, i≤H

namespace Bump

def ctx : Context Bump where
  input s := pair (num s.x) (counter s.l)
  size s := s.H+2
  ample _ := Nat.le_add_left ..

def again (s : Bump) := s.l≠[] ∧ s.x=s.l.headD 0

def next (s : Subtype again) : Bump :=
  ⟨s.val.x+1,s.val.l.tail,s.val.H,by
    have := s.val.hi
    have y := List.length_pos_iff.mpr s.property.1
    rw [List.length_tail]; omega,
    fun _ m => s.val.digits _ (List.mem_of_mem_tail m)⟩

def word : Word 0 ctx (fun s => s.x) :=
  ⟨(Fast.input ctx).left,Short.nat ((Poly.size ctx).mono
    (by intro i; have := i.hi; simp only [ctx]; omega))⟩
def length : Word 0 ctx (fun s => s.l.length) :=
  ⟨(Fast.input ctx).right.left,Short.nat ((Poly.size ctx).mono
    (by intro i; have := i.hi; simp only [ctx]; omega))⟩
def list : Fast 0 ctx (fun s => numbersN s.l) := (Fast.input ctx).right.right

variable {I : Type} {D : Context I} {e : I → Bump}

def cons (r : Access D ctx e) (m : ∀ i, (e i).l≠[]) :
    Fast 0 D (fun i => pair (num ((e i).l.headD 0)) (numbersN (e i).l.tail)) := by
  apply (list.atCtx r).eq
  intro i
  have h := m i
  cases g : (e i).l with
  | nil => contradiction
  | cons => rfl

def test : Test 0 ctx again := by
  have nil : Test 0 ctx (fun i => i.l=[]) := list.isNil.iff
    (by intro i; cases i.l <;> simp [numbersN])
  have h : Word 0 ctx (fun i => i.l.headD 0) := by
    refine ⟨nil.choose ?_ ?_,Short.nat ((Poly.size ctx).mono ?_)⟩
    · intro J E e r q; exact (Word.int E 0).read.eq (by intro i; rw [q]; rfl)
    · intro J E e r q; exact (cons r q).left
    intro i
    by_cases b : i.l=[]
    · simp [b]
    have m : i.l.headD 0 ∈ i.l := by cases g : i.l <;> simp_all
    exact Nat.le_trans (i.digits _ m) (Nat.le_add_right ..)
  exact nil.neg.and (word.eqNat h)

theorem suffix (s : Subtype again) :
    add s.val.x s.val.l=add (next s).x (next s).l := by
  have y := s.property
  unfold again at y
  change add s.val.x s.val.l=add (s.val.x+1) s.val.l.tail
  cases g : s.val.l with
  | nil => exact (y.1 g).elim
  | cons x l =>
    simp only [g,List.headD_cons] at y
    rw [Calendar.add,ite_eq_left y.2]; rfl

theorem stop (s : {s : Bump // ¬again s}) :
    add s.val.x s.val.l=s.val.x::s.val.l := by
  have y := s.property
  unfold again at y
  cases g : s.val.l with
  | nil => rfl
  | cons x l =>
    simp only [g,List.headD_cons] at y
    rw [Calendar.add,ite_eq_right (fun h => y ⟨by simp,h⟩)]

def solve : Fast 1 ctx (fun s => counter (add s.x s.l)) := by
  have a := Access.keep ctx again
  have b := Access.reject ctx again
  have y : Poly ctx (fun s => s.l.length) :=
    (Poly.size _).mono (by intro i; simp only [ctx]; have := i.hi; omega)
  apply Work.fast (e:=y.add (.const _ 1))
  apply Work.path test next (fun _ => rfl) (fun _ => 1)
  · intro s
    have := List.length_pos_iff.mpr s.property.1
    simp only [next,List.length_tail]
    omega
  · apply Work.weaken _ (fun _ => Nat.succ_pos _)
    exact ((length.succ.read.atCtx b).both
      ((word.read.atCtx b).both (list.atCtx b))).eq (by intro i; rw [stop]; rfl)
  · exact (word.succ.read.atCtx a).both
      ((((length.atCtx a).natSub (m:=fun _ => 1) (Word.int _ 1)).read.eq
        (by intro i; simp only [next,List.length_tail])).both (cons a (fun i => i.property.1)).right)
  · exact (Fast.last _ _).eq (by intro i; rw [suffix])

end Bump

def carryFast {I : Type} {D : Context I} {l : I → List Nat} {H : I → Nat}
    (q : Poly D H) (r : Fast 1 D (fun i => counter (l i)))
    (y : ∀ i, (l i).length≤H i) (z : ∀ i, ∀ x∈l i, x≤H i) :
    Fast 1 D (fun i => counter (tick (l i))) :=
  Bump.solve.fromContext (fun i => ⟨0,l i,H i,by simpa using y i,z i⟩)
    ((Word.int _ 0).read.both r) (q.add (Poly.const _ 2))

end Two.Machine
