module
public import Two.Frontier.OrderTests

@[expose] public section

namespace Two.Label

/-- A record in the sorted alphabet. Handles sort first, then finishes,
then starts, at a fixed value. The last field separates coincident keys. -/
structure Letter where
  value : Nat
  role : Nat
  id : Nat
  deriving DecidableEq

def lt (a b : Letter) := a.value < b.value ∨
  (a.value = b.value ∧ (a.role < b.role ∨ (a.role = b.role ∧ a.id < b.id)))

instance : LT Letter := ⟨lt⟩
instance (a b : Letter) : Decidable (a < b) := by change Decidable (lt a b); unfold lt; infer_instance

theorem lt_trans {a b c : Letter} (x : a < b) (y : b < c) : a < c := by
  change lt a b at x
  change lt b c at y
  change lt a c
  unfold lt at *
  omega

theorem irrefl (a : Letter) : ¬ a < a := by
  change ¬ lt a a
  unfold lt; omega

theorem tri (a b : Letter) : a < b ∨ a = b ∨ b < a := by
  change lt a b ∨ a = b ∨ lt b a
  cases a; cases b
  simp [lt]
  omega

theorem lt_or_gt {a b : Letter} (e : a ≠ b) : a < b ∨ b < a := by
  rcases tri a b with h|h|h
  · exact .inl h
  · contradiction
  · exact .inr h

def handle (i : Nat) : Letter := ⟨i,0,i⟩
def finish (j : Job) : Letter := ⟨j.r,1,j.id⟩
def start (j : Job) : Letter := ⟨j.l,2,j.id⟩

theorem start_lt_finish (i j : Job) : start i < finish j ↔ i.l < j.r := by
  change lt (start i) (finish j) ↔ _
  simp [lt,start,finish]

structure Ticket where
  job : Job
  role : Nat
  deriving DecidableEq

def Ticket.key (e : Ticket) : Letter :=
  ⟨if e.role = 0 then e.job.id else if e.role = 1 then e.job.r else e.job.l,
    e.role,e.job.id⟩

def three (j : Job) : List Ticket := [⟨j,0⟩,⟨j,1⟩,⟨j,2⟩]

def tickets (s : List Job) := s.flatMap three

def owners (xs : List Ticket) := (xs.filter (fun e => decide (e.role = 0))).map Ticket.job

def priority (a b : Ticket) := decide (¬ b.key < a.key)

theorem priority_trans (a b c : Ticket) (x : priority a b) (y : priority b c) :
    priority a c := by
  simp only [priority,decide_eq_true_eq] at *
  intro e
  rcases tri b.key a.key with h|h|h
  · contradiction
  · exact y (by rw [h]; exact e)
  · exact y (lt_trans e h)

theorem priority_total (a b : Ticket) : priority a b = true ∨ priority b a = true := by
  simp only [priority,decide_eq_true_eq]
  by_cases e : b.key < a.key
  · exact .inr fun g => irrefl _ (lt_trans e g)
  · exact .inl e

variable {s : List Job} {a b : Ticket}

@[simp] theorem mem_three (e : Ticket) (j : Job) : e ∈ three j ↔ e.job = j ∧ e.role < 3 := by
  cases e
  simp [three]
  grind

@[simp] theorem mem_tickets (e : Ticket) (s : List Job) :
    e ∈ tickets s ↔ e.job ∈ s ∧ e.role < 3 := by simp [tickets,and_left_comm]

@[simp] theorem owners_tickets (s : List Job) : owners (tickets s) = s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    change owners (three j ++ tickets s) = _
    unfold owners at *
    simp [three,ih]

@[simp] theorem tickets_len (s : List Job) : (tickets s).length = 3*s.length := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    change (three j ++ tickets s).length = _
    rw [List.length_append,ih,show (three j).length = 3 from rfl]; simp; omega

theorem owners_perm {xs ys : List Ticket} (p : xs.Perm ys) :
    (owners xs).Perm (owners ys) := (p.filter _).map _

theorem unique_ticket (c : Clean s) (h : a ∈ tickets s) (k : b ∈ tickets s)
    (e : a.key = b.key) : a = b := by
  have q := c.unique ((mem_tickets ..).mp h).1 ((mem_tickets ..).mp k).1
    (congrArg Letter.id e)
  have u : a.role = b.role := congrArg Letter.role e
  cases a; cases b; simp_all

theorem ticket_nodup (c : Clean s) : ((tickets s).map Ticket.key).Nodup := by
  induction s with
  | nil => exact .nil
  | cons j s ih =>
    change ((three j ++ tickets s).map Ticket.key).Nodup
    rw [List.map_append]
    have d := List.nodup_cons.mp c.1
    refine List.nodup_append.mpr ⟨?_,ih (c.sub ((List.Sublist.refl s).cons j)),?_⟩
    · simp [three,Ticket.key]
    intro x hx y hy e
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,v,rfl⟩ := List.mem_map.mp hy
    have z : a.job.id = b.job.id := congrArg Letter.id e
    rw [((mem_three ..).mp u).1] at z
    exact d.1 (List.mem_map.mpr ⟨_,((mem_tickets ..).mp v).1,z.symm⟩)

def sorted (s : List Job) := (tickets s).mergeSort priority

theorem sorted_perm (s : List Job) : (sorted s).Perm (tickets s) :=
  List.mergeSort_perm ..

theorem sorted_order (c : Clean s) :
    (sorted s).Pairwise (fun a b => a.key < b.key) := by
  have x := List.pairwise_mergeSort priority_trans (fun a b => Bool.or_eq_true_iff.mpr (priority_total a b)) (tickets s)
  have y := (ticket_nodup c).perm ((sorted_perm _).map _).symm
  have z := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp y)
  apply (x.and z).imp
  rintro a b ⟨l,r⟩
  exact (lt_or_gt r).resolve_right (of_decide_eq_true l)

end Two.Label
