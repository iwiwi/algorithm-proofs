module

public import Two.Listing.Leaf

@[expose] public section
namespace Two.Output
open Label Label.Rope Machine Cell

/-- A stack element is one pointer. No arithmetic on the height or
subtree count is needed. -/
def push (a : Acc) (s : Rope) (l : List Rope) : Acc × List Rope :=
  if a.awake s.items then
    if s.rank = 0 then (a.feed s.items,l)
    else if s.wide then (a,s.low::s.mid::s.high::l)
    else (a,s.low::s.high::l)
  else (a,l)

theorem advance (a : Acc) (s : Rope) (l : List Rope) :
    let p := push a s l
    finish p.1 p.2 = finish a (s::l) ∧ 1+remaining p.1 p.2 ≤ remaining a (s::l) := by
  cases s with
  | page ts =>
    simp only [push,rank,items,ite_true,finish,remaining,visits,expanded]
    split
    · exact ⟨rfl,Nat.le_refl _⟩
    next e => rw [Acc.skip e]; exact ⟨rfl,Nat.le_refl _⟩
  | two x y =>
    simp only [push,rank,items,Nat.succ_ne_zero,ite_false,wide,Bool.false_eq_true,
      finish,remaining,visits,expanded]
    split
    · simp only [low,high,finish,remaining,visits,Acc.append]
      exact ⟨True.intro,by omega⟩
    next e => rw [Acc.skip e]; exact ⟨rfl,Nat.le_refl _⟩
  | three x y z =>
    simp only [push,rank,items,Nat.succ_ne_zero,ite_false,wide,ite_true,
      finish,remaining,visits,expanded]
    split
    · simp only [low,mid,high,finish,remaining,visits,Acc.append]
      exact ⟨True.intro,by omega⟩
    next e => rw [Acc.skip e]; exact ⟨rfl,Nat.le_refl _⟩

theorem push_safe (a : Acc) {s : Rope} {l : List Rope}
    (ok : Safe s) (later : ∀ t ∈ l, Safe t) : ∀ t ∈ (push a s l).2, Safe t := by
  unfold push
  split
  · split
    · exact later
    next e =>
      rcases ok with g|rfl
      · cases s with
        | page => exact (e rfl).elim
        | two x y =>
          simp only [wide,Bool.false_eq_true,ite_false,low,high,List.forall_mem_cons]
          exact ⟨Or.inl g.2.1,Or.inl g.2.2,later⟩
        | three x y z =>
          simp only [wide,ite_true,low,mid,high,List.forall_mem_cons]
          exact ⟨Or.inl g.2.2.1,Or.inl g.2.2.2.1,Or.inl g.2.2.2.2,later⟩
      · exact (e rfl).elim
  · exact later

structure Task where
  a : Acc
  stack : List Rope
  safe : ∀ t ∈ stack, Safe t

namespace Task
/-- A fixed size parameter makes the polynomial a constant, uniformly
in the alphabet, the number of tickets, the height and the stack. -/
def ctx : Context Task where
  input i := pair i.a.bytes (serial Rope.bytes i.stack)
  size _ := 2
  ample _ := Nat.le_refl _

def cost (i : Task) := remaining i.a i.stack
def result (i : Task) := rawList (finish i.a i.stack).out
def more (i : Task) := i.stack ≠ []
def tree (j : Subtype more) := j.val.stack.head j.property

theorem decomp (j : Subtype more) : tree j :: j.val.stack.tail = j.val.stack :=
  List.cons_head_tail j.property

theorem top_safe (j : Subtype more) : Safe (tree j) :=
  j.val.safe _ (List.head_mem j.property)

def next (j : Subtype more) : Task :=
  let p := push j.val.a (tree j) j.val.stack.tail
  ⟨p.1,p.2,push_safe _ (top_safe j)
    (fun t m => j.val.safe t (List.mem_of_mem_tail m))⟩

theorem step (j : Subtype more) : (next j).result = j.val.result ∧ 1+(next j).cost ≤ j.val.cost := by
  have h := advance j.val.a (tree j) j.val.stack.tail
  dsimp only at h
  rw [decomp] at h
  exact ⟨congrArg (fun a : Acc => rawList a.out) h.1,h.2⟩

def data : Fast 0 ctx (fun i => pair i.a.bytes (serial Rope.bytes i.stack)) := Fast.input ctx

def test : Test 0 ctx more := (isEmpty data.right).neg

def first : Fast 0 (ctx.keep more) (fun j => (tree j).bytes) :=
  (seeHead (data.right.atCtx (Access.keep ctx more)) Subtype.property).1

def tail : Fast 0 (ctx.keep more) (fun j => serial Rope.bytes j.val.stack.tail) :=
  (seeHead (data.right.atCtx (Access.keep ctx more)) Subtype.property).2

def expand : Fast 0 (ctx.keep more) (fun j => ctx.input (next j)) := by
  have a := data.left.atCtx (Access.keep ctx more)
  apply (awake_test a first).choose
  · intro J E f r h
    have v := first.atCtx r
    apply (leafTest v).choose
    · intro K F e p q
      have g := r.comp p
      have y := read_leaf (a.atCtx g) (v.atCtx p) (fun _ => top_safe _) q
      exact (y.both (tail.atCtx g)).eq fun j => by
        simp only [ctx,next,push,h (e j),ite_true,show (tree (f (e j))).rank = 0 from q j]
    · intro K F e p q
      have g := r.comp p
      have pos : ∀ j, 0 < (tree (f (e j))).rank := fun j => Nat.pos_of_ne_zero (q j)
      have x := children (v.atCtx p) pos
      apply (wideTest (v.atCtx p) pos).choose
      · intro M G m l w
        have k := g.comp l
        have y := x.atCtx l
        have b := y.left.both ((middle ((v.atCtx p).atCtx l) (fun _ => pos _) w).both
          (y.right.right.both (tail.atCtx k)))
        exact ((a.atCtx k).both b).eq fun j => by
          simp only [ctx,next,push,h (e (m j)),ite_true,q (m j),ite_false,w j,serial_cons]
      intro M G m l w
      have k := g.comp l
      have y := x.atCtx l
      have b := y.left.both (y.right.right.both (tail.atCtx k))
      exact ((a.atCtx k).both b).eq fun j => by
        simp only [ctx,next,push,h (e (m j)),ite_true,q (m j),ite_false,w j,Bool.false_eq_true,serial_cons]
  · intro J E e r h
    exact ((a.atCtx r).both (tail.atCtx r)).eq fun j => by
      simp only [ctx,next,push,ite_eq_right (h j)]

def algo : Work 0 ctx cost result := by
  apply Work.path test next (fun _ => rfl) (fun _ => 1) (fun i => (step i).2)
  · have c := data.left.atCtx (Access.reject ctx more)
    unfold Acc.bytes at c
    refine (c.right.right.weaken ?_).eq ?_
    · intro i
      have q := Decidable.byContradiction (p:=i.val.stack=[]) i.property
      rw [cost,q,remaining]
      exact Nat.le_refl 1
    · intro i
      have q := Decidable.byContradiction (p:=i.val.stack=[]) i.property
      rw [result,q,finish]
  · exact expand
  · exact (Fast.last _ _).eq fun i => (step i).1

end Task
end Two.Output
