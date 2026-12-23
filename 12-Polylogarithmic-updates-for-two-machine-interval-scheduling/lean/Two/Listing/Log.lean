module
public import Two.Ordered

@[expose] public section
namespace Two.Ordered.Driver

/-! Each optional listing has its own scratch arena. Its cost includes
copying the answer to the caller, at which point the arena can be retired.
The driver records this charge separately from the count and the edit. -/

structure Answer (α : Type) where
  count : Nat
  data : RAM.Datum α
  extra : Nat

variable {α : Type}

def charges : List (Answer α) → Nat
  | [] => 0
  | x :: xs => x.extra + charges xs

def scratch : List (Answer α) → Nat
  | [] => 0
  | x :: xs => max x.extra (scratch xs)

variable [LE α] [LT α] [DecidableLE α] [DecidableLT α] {R n : Nat} {s : List (Job α)}

def Answer.Valid (R : Nat) (s : List (Job α)) (a : Answer α) : Prop :=
  Maximum s a.count ∧ a.extra ≤ R * listingSize s.length a.count ∧
    ∃ jobs p : List (Job α), a.data = rawList jobs ∧ p.Perm jobs ∧ p.Sublist s ∧
      Feasible jobs ∧ jobs.length = a.count

theorem Answer.Valid.bound {a : Answer α} (h : a.Valid R s) (m : s.length ≤ n) :
    a.extra ≤ R*(2*n+1) := by
  obtain ⟨_,f,_,_,_,p,q,_,e⟩ := h
  have t := p.length_eq
  have b := q.length_le
  have k := listing_linear s.length a.count (by omega)
  exact Nat.le_trans f (Nat.mul_le_mul_left _ (by omega))

variable [DecidableEq α] {us : List (Request α)} {l : List (Answer α)}

/-- One answer per request, in order. -/
def Correct (R : Nat) (s : List (Job α)) : List (Request α) → List (Answer α) → Prop
  | [], [] => True
  | u::us, a::xs => a.Valid R (u.apply s) ∧ Correct R (u.apply s) us xs
  | _, _ => False

omit [LE α] [DecidableLE α] [DecidableLT α] in
theorem size (p : TracesFit n s us) : s.length ≤ n := by
  cases us with
  | nil => exact p
  | cons => exact p.1

/-- Sum the output budgets with their own current sizes, after each edit. -/
def demand (s : List (Job α)) : List (Request α) → List (Answer α) → Nat
  | u::us, a::xs =>
    let p := u.apply s
    listingSize p.length a.count + demand p us xs
  | _, _ => 0

theorem Correct.bound (v : Correct R s us l) (p : TracesFit n s us) :
    charges l ≤ R * demand s us l ∧ scratch l ≤ R*(2*n+1) := by
  induction us generalizing s l with
  | nil =>
    cases l
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · contradiction
  | cons u us ih =>
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨h,t⟩ := v
      obtain ⟨x,y⟩ := ih t p.2.2
      refine ⟨?_,Nat.max_le.mpr ⟨h.bound (size p.2.2),y⟩⟩
      simp only [charges,demand,Nat.mul_add]
      exact Nat.add_le_add h.2.1 x

theorem bundled {a : Answer α} (h : a.Valid R s) (v : Correct R s us l)
    (p : TracesFit n s us) :
    charges (a::l) ≤ R * (listingSize s.length a.count + demand s us l) ∧
    scratch (a::l) ≤ R*(2*n+1) := by
  obtain ⟨x,y⟩ := v.bound p
  refine ⟨?_,Nat.max_le.mpr ⟨h.bound (size p),y⟩⟩
  rw [charges,Nat.mul_add]
  exact Nat.add_le_add h.2.1 x

end Two.Ordered.Driver
