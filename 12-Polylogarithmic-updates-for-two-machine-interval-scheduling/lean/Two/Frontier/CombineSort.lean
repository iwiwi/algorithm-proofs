module
public import Two.Frontier.Spelling

@[expose] public section

namespace Two.Label

open Machine Cell

def Small (l : List Ticket) := ∀ e ∈ l, e.role < 3

theorem Small.sub {l t : List Ticket} (h : Small l) (p : t.Sublist l) : Small t :=
  fun _ m => h _ (p.subset m)

theorem Small.sort {l : List Ticket} (h : Small l) : Small (l.mergeSort priority) :=
  fun _ m => h _ ((List.mergeSort_perm l priority).mem_iff.mp m)

/-- The merge consumes exactly one head at each nontrivial step. -/
structure Mix where
  a : List Ticket
  b : List Ticket
  first : Small a
  last : Small b

namespace Mix

def ctx : Context Mix where
  input i := pair (serial Ticket.cell i.a) (serial Ticket.cell i.b)
  size _ := 2
  ample _ := Nat.le_refl _

def pay (i : Mix) := i.a.length+i.b.length+1
def both (i : Mix) := i.a ≠ [] ∧ i.b ≠ []
def ans (i : Mix) := serial Ticket.cell (i.a.merge i.b priority)

def left (i : Subtype both) := i.val.a.head i.property.1
def right (i : Subtype both) := i.val.b.head i.property.2
def choose (i : Subtype both) := priority (left i) (right i)
def cutA (i : Subtype both) : Mix :=
  ⟨i.val.a.tail,i.val.b,i.val.first.sub (List.tail_sublist _),i.val.last⟩
def cutB (i : Subtype both) : Mix :=
  ⟨i.val.a,i.val.b.tail,i.val.first,i.val.last.sub (List.tail_sublist _)⟩
def next (i : Subtype both) := if choose i then cutA i else cutB i

theorem law (i : Subtype both) :
    ans i.val = pair (if choose i then (left i).cell else (right i).cell) (ans (next i)) := by
  obtain ⟨⟨a,b,c,d⟩,u,v⟩ := i
  cases a <;> cases b <;> try contradiction
  simp [ans,next,choose,left,right,cutA,cutB,List.cons_merge_cons]
  split <;> simp [*]

theorem cost (i : Subtype both) : 1+(next i).pay ≤ i.val.pay := by
  have a := List.length_pos_iff.mpr i.property.1
  have b := List.length_pos_iff.mpr i.property.2
  unfold next
  split <;> simp [pay,cutA,cutB] <;> omega

def algo : Work 0 ctx pay ans := by
  have a : Fast 0 ctx (fun i => serial Ticket.cell i.a) := (Fast.input ctx).left
  have b : Fast 0 ctx (fun i => serial Ticket.cell i.b) := (Fast.input ctx).right
  have t : Test 0 ctx both := ((isEmpty a).neg.and (isEmpty b).neg)
  have k := Access.keep ctx both
  have x := seeHead (a.atCtx k) (fun i => i.property.1)
  have y := seeHead (b.atCtx k) (fun i => i.property.2)
  have u := seenTicket (e:=left) x.1 (fun i => i.val.first _ (List.head_mem _))
  have v := seenTicket (e:=right) y.1 (fun i => i.val.last _ (List.head_mem _))
  have ch : Test 0 (ctx.keep both) (fun i => choose i = true) :=
    (v.lt u).neg.iff (by simp [choose,priority])
  refine Work.path t next (fun _ => rfl) (fun _ => 1) cost ?_ ?_ ?_
  · have r := Access.reject ctx both
    refine (((isEmpty a).atCtx r).ite (b.atCtx r) (a.atCtx r)).weaken
      (n:=fun i => (i.val).pay) (fun _ => Nat.succ_pos _) |>.eq ?_
    intro i
    have g : ¬ both i.val := i.property
    unfold both at g
    by_cases h : i.val.a = []
    · simp [ans,h]
    · have w : i.val.b = [] := Classical.byContradiction (fun p => g ⟨h,p⟩)
      simp [ans,h,w]
  · refine (ch.ite (x.2.both (b.atCtx k)) ((a.atCtx k).both y.2)).eq ?_
    intro i
    unfold next
    split <;> rfl
  · have p := ch.ite x.1 y.1
    exact ((p.plus _).both (Fast.last _ _)).eq (fun i => (law i).symm)

end Mix

def mergeWork {I : Type} {D : Context I} {a b : I → List Ticket} {m : I → Nat}
    (u : ∀ i, Small (a i)) (v : ∀ i, Small (b i))
    (r : Fast 0 D (fun i => pair (serial Ticket.cell (a i)) (serial Ticket.cell (b i))))
    (k : ∀ i, (a i).length+(b i).length+1 ≤ m i) :
    Work 0 D m (fun i => serial Ticket.cell ((a i).merge (b i) priority)) :=
  (Mix.algo.adapt (fun i => ⟨_,_,u i,v i⟩) r (Poly.const D 2)).weaken k

end Two.Label
