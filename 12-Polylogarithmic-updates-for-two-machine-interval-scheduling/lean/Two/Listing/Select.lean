module

public import Two.Frontier.Register
public import Two.Greedy

@[expose] public section

namespace Two.Output
open Label Label.Shelf

/-! Read only the finish tickets, in increasing key order. A machine
availability is either bottom (index 0) or an input symbol (successor
index). The accumulator prepends every accepted occurrence. -/

def finishes (l : List Ticket) :=
  (l.filter fun e => decide (e.role = 1)).map Ticket.job

@[simp] theorem finishes_append (l r : List Ticket) :
    finishes (l++r) = finishes l ++ finishes r := by simp [finishes]

@[simp] theorem finishes_three (l : List Job) : finishes (tickets l) = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change finishes (three j ++ tickets l) = _
    rw [finishes_append,ih]
    rfl

theorem finish_perm {P : Int} {s : Shelf} (h : s.Open P) : (finishes s.items).Perm s.pool := by
  have p : (finishes s.items).Perm (finishes (tickets s.pool)) :=
    (h.items.filter _).map _
  rwa [finishes_three] at p

theorem finish_order {s : Shelf} (h : s.Good) : Ordered (finishes s.items).reverse := by
  apply List.pairwise_reverse.mpr
  apply List.pairwise_map.mpr
  apply (h.order.filter _).imp_of_mem
  intro a b u v e
  have x := of_decide_eq_true (List.mem_filter.mp u).2
  have y := of_decide_eq_true (List.mem_filter.mp v).2
  change Label.lt a.key b.key at e
  simp [Label.lt,Ticket.key,x,y] at e
  omega

structure Acc where
  x : Nat
  y : Nat
  out : List Job

namespace Acc

def start : Acc := ⟨0,0,[]⟩

def front (a : Acc) : Front := ⟨a.x-1,a.y-1,a.out.length⟩

def offer (a : Acc) (j : Job) : Acc :=
  if a.y ≤ j.l+1 then ⟨a.x,j.r+1,j::a.out⟩
  else if a.x ≤ j.l+1 then ⟨a.y,j.r+1,j::a.out⟩ else a

def feed (a : Acc) (l : List Ticket) := (finishes l).foldl offer a

theorem append (a : Acc) (l r : List Ticket) :
    a.feed (l++r) = (a.feed l).feed r := by simp [feed]

theorem cons (a : Acc) (e : Ticket) (l : List Ticket) :
    a.feed (e::l) = (if e.role = 1 then a.offer e.job else a).feed l := by
  by_cases s : e.role = 1 <;> simp [feed,finishes,s]

def process (p : List Job) := p.reverse.foldl offer start

theorem process_cons (j : Job) (p : List Job) :
    process (j::p) = (process p).offer j := by simp [process]

theorem offer_front (a : Acc) (j : Job) : (a.offer j).front = step j a.front := by
  simp only [offer,step,front,show a.y-1 ≤ j.l ↔ a.y ≤ j.l+1 by omega,
    show a.x-1 ≤ j.l ↔ a.x ≤ j.l+1 by omega]
  split
  · rfl
  split <;> rfl

theorem result (p : List Job) :
    (process p).front = scan p ∧ (process p).out.Sublist p ∧ scan (process p).out = scan p := by
  induction p with
  | nil => exact ⟨rfl,.slnil,rfl⟩
  | cons j p ih =>
    obtain ⟨g,t,h⟩ := ih
    rw [process_cons,offer_front,g,scan]
    refine ⟨rfl,?_⟩
    rw [offer]
    split
    · exact ⟨t.cons_cons _,by rw [scan,h]⟩
    split
    · exact ⟨t.cons_cons _,by rw [scan,h]⟩
    next u v =>
      refine ⟨t.cons _,?_⟩
      rw [h,← g,step]
      rw [ite_eq_right (show ¬ (process p).front.y ≤ j.l by simp [front]; omega),
        ite_eq_right (show ¬ (process p).front.x ≤ j.l by simp [front]; omega)]

theorem optimal {p : List Job} (v : Valid p) (o : Ordered p) :
    Feasible (process p).out ∧ Maximum p (process p).out.length := by
  obtain ⟨e,h,a⟩ := result p
  have z : (process p).out.length = (scan p).n := congrArg Front.n e
  obtain ⟨s,b,c,t,r,q,x,y⟩ := chosen
    (p:=(process p).out) (fun j m => v _ (h.subset m))
  have eq := t.eq_of_length (q.trans (by rw [a,z]))
  subst s
  exact ⟨sched_feasible ⟨b,c,r,x.1,y.1⟩,by rw [z]; exact greedy_maximum o v⟩

end Acc

def selected (s : Shelf) := (Acc.start.feed s.items).out

theorem selection {P : Int} {s : Shelf} {l : List Job} (h : s.Open P) (e : s.pool.Perm l) :
    (∃ p : List Job, p.Perm (selected s) ∧ p.Sublist l) ∧ Feasible (selected s) ∧
    Maximum l (selected s).length := by
  let p := (finishes s.items).reverse
  have a : p.Perm s.pool := (List.reverse_perm _).trans (finish_perm h)
  have t : Valid p := fun i m => h.clean.2 _ (a.mem_iff.mp m)
  have b : (Acc.process p).out = selected s := by simp [Acc.process,p,selected,Acc.feed]
  rw [← b]
  obtain ⟨f,k⟩ := Acc.optimal t (finish_order h.good)
  exact ⟨List.exists_perm_sublist (Acc.result p).2.1 (a.trans e),f,k.perm (a.trans e)⟩

end Two.Output
