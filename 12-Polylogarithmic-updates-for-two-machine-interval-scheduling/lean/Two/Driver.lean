module
public import Two.Implementation
public import Two.Replay
public import Two.RankTrace
public import Two.Listing.Log

@[expose] public section
namespace Two.Ordered

open Machine RAM RAM.Datum

/-- One program, one time coefficient and one listing constant work on all ordered alphabets. -/
theorem implemented :
    ∃ k C, ∀ (α : Type) [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
      [Std.IsLinearOrder α] [Std.LawfulOrderLT α], SchedulesOnline α scheduler k C := by
  obtain ⟨k,C,t⟩ := RAM.implemented
  exact ⟨k,C,fun _ _ _ _ _ _ _ _ => transfer t⟩

/-!
A diagnostic driver for the concrete programs. It runs initialization,
each edit and each report, including the second initialization when the
edit program exports a list. It also reconstructs the charges. Here n
only sets delivery charges. The depth guard on the host interpreter
does not occur in the programs. The driver keeps the answers for tests.
Its own log, guard and counters are external to the scheduling machine.
-/
namespace Driver

variable {α : Type}

def length : Datum α → Nat
  | .pair _ t => length t + 1
  | _ => 0

theorem length_spec (s : List (Job α)) : length (rawList s) = s.length := by
  induction s <;> simp_all [rawList,length]

variable [LE α] [DecidableLE α]

/-- Run on an encoded input using guard g. -/
def start (A : Algorithm) (width n g : Nat) (s : Datum α) : Option (Datum α × Nat) := do
  let (z,t) ← interpret width g A.init s
  return (z,RAM.delivery n (length s)+t)

/-- The middle result is the cumulative allocation charge kept alive. -/
def advance (A : Algorithm) (width n g : Nat) (z : Datum α) (used : Nat)
    (u : Request α) : Option (Datum α × Nat × Nat) := do
  let (.pair (.num flag) x,t) ← interpret width g A.update (pair z (rawEdit u)) | none
  let w := RAM.delivery n 0+t
  if flag = 0 then return (x,used+w,w)
  if flag ≠ 1 then none else
    let (y,b) ← start A width n g x
    return (y,b,w+b)

def observe (A : Algorithm) (width n g : Nat) (z : Datum α) : Option (Answer α × Nat) := do
  let (.num (.ofNat k),t) ← interpret width g A.report z | none
  let (w,b) ← interpret width g A.listing z
  return (⟨k,w,32*(k+1)+b⟩,RAM.delivery n 0+t)

structure Log (α : Type) where
  answers : List (Answer α)
  total : Nat
  peak : Nat
  longestRead : Nat

def play (A : Algorithm) (width n g : Nat) (z : Datum α) (used : Nat) :
    List (Request α) → Option (Log α)
  | [] => some ⟨[],0,used,0⟩
  | u :: us => do
    let (y,b,w) ← advance A width n g z used u
    let (k,d) ← observe A width n g y
    let tail ← play A width n g y (b+d) us
    return ⟨k :: tail.answers,w+d+tail.total,max (used+w+d) tail.peak,
      max d tail.longestRead⟩

structure Summary (α : Type) where
  initial : Answer α
  startup : Nat
  cost : Nat
  peak : Nat
  longestRead : Nat
  reports : List (Answer α)

def drive (A : Algorithm) (width n g : Nat) (s : List (Job α)) (us : List (Request α)) :
    Option (Summary α) := do
  let (z,b) ← start A width n g (rawList s)
  let (k,d) ← observe A width n g z
  let l ← play A width n g z (b+d) us
  return ⟨k,b+d,b+d+l.total,max (b+d) l.peak,max d l.longestRead,l.answers⟩

variable [LT α] [DecidableLT α] [DecidableEq α]

variable {A : Algorithm} {width n g R d b w used i total V : Nat}
  {s : List (Job α)} {us : List (Request α)} {u : Request α} {z y : Datum α}

omit [LT α] [DecidableLT α] [DecidableEq α] in
theorem initial (a : Opened width A n s z b) (m : b ≤ g) :
    start A width n (g+1) (rawList s) = some (z,b) := by
  obtain ⟨t,h,rfl⟩ := a
  simp [start,h.replay (n:=g) (by omega),length_spec]

omit [DecidableEq α] in
theorem read (a : Counted width A n s z R d) (m : d ≤ g) (p : s.length ≤ n)
    (room : R*(2*n+1) ≤ g) :
    ∃ k, observe A width n (g+1) z = some (k,d) ∧ k.Valid R s ∧ d ≤ RAM.delivery n 0+1 := by
  obtain ⟨k,h,q,rfl,jobs,l,t,r,u,v,f,e,w⟩ := a
  have size := u.length_eq
  have sub := v.length_le
  have hsize := listing_linear s.length k (by omega)
  have b := Nat.mul_le_mul_left R (show listingSize s.length k ≤ 2*n+1 by omega)
  refine ⟨⟨k,rawList jobs,32*(k+1)+t⟩,?_,⟨q,w,jobs,l,rfl,u,v,f,e⟩,Nat.le_refl _⟩
  simp [observe,h.replay (n:=g) (by omega),r.replay (n:=g) (by omega)]

omit [LT α] [DecidableLT α] in
theorem step (a : Edited width A n u s z used y b w) (m : w ≤ g) :
    advance A width n (g+1) z used u = some (y,b,w) := by
  cases a with
  | keep h => simp [advance,h.replay (n:=g) (by omega)]
  | renew h _ init =>
    simp [advance,h.replay (n:=g) (by omega),initial init (g:=g) (by omega)]

theorem history (a : Trace width A n R V s us z used total) (m : total ≤ g)
    (fit : TracesFit n s us) (room : R*(2*n+1) ≤ g) :
    used ≤ V ∧ ∃ l, play A width n (g+1) z used us = some l ∧
      Correct R s us l.answers ∧ l.total = total ∧ l.peak ≤ V ∧ l.longestRead ≤ RAM.delivery n 0+1 := by
  induction us generalizing s z used total with
  | nil =>
    rw [Trace] at a
    exact ⟨a.1,⟨[],0,used,0⟩,rfl,True.intro,a.2.symm,a.1,Nat.zero_le _⟩
  | cons u us ih =>
    rw [Trace] at a
    obtain ⟨y,b,w,d,t,e,c,p,rfl,r⟩ := a
    obtain ⟨k,h,q,lim⟩ := read c (g:=g) (by omega) (size fit.2.2) room
    obtain ⟨_,l,f,v,eq,space,cost⟩ := ih r (by omega) fit.2.2
    refine ⟨by omega,⟨k::l.answers,w+d+l.total,max (used+w+d) l.peak,
      max d l.longestRead⟩,?_,⟨q,v⟩,by simp [eq],Nat.max_le.mpr ⟨p,space⟩,
      Nat.max_le.mpr ⟨lim,cost⟩⟩
    simp [play,step e (g:=g) (by omega),h,f]

/-- Actual interpreter results, with a recursion guard large enough for
every individual call. The same finite program works for all inputs. -/
theorem verified :
    ∃ k C, ∀ (α : Type) [LE α] [LT α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
      [Std.IsLinearOrder α] [Std.LawfulOrderLT α] (n : Nat) (s : List (Job α)) (us : List (Request α)) (g width : Nat),
    Clean s → TracesFit n s us → 1 ≤ width → width ≤ bits (n+1) →
    let factor := k * (bits (n+1))^9
    (k * (bits (n+1))^6 * (s.length+1) + factor*us.length)/width ≤ g → C*(2*n+1) ≤ g →
    ∃ l, drive scheduler width n (g+1) s us = some l ∧
      l.initial.Valid C s ∧ Correct C s us l.reports ∧
      width*l.startup ≤ k * (bits (n+1))^6 * (s.length+1) ∧ width*l.cost ≤ k * (bits (n+1))^6 * (s.length+1) + factor*us.length ∧
      l.peak ≤ factor*(n+1)/width ∧ l.longestRead ≤ RAM.delivery n 0+1 ∧
      charges (l.initial::l.reports) ≤
        C * (listingSize s.length l.initial.count + demand s us l.reports) ∧
      scratch (l.initial::l.reports) ≤ C*(2*n+1) := by
  obtain ⟨k,C,proof⟩ := implemented
  refine ⟨k,C,?_⟩
  intro β _ _ _ _ _ _ _ n s us g width v r lo hi f guard room
  obtain ⟨z,b,d,t,a,c,x,y,m⟩ := (proof β).2 n s us v r width lo hi
  have bound : b+d+t ≤ g := by
    apply Nat.le_trans _ guard
    rw [Nat.le_div_iff_mul_le lo, Nat.mul_comm]
    exact m
  obtain ⟨j,h,q,cost⟩ := read c (g:=g) (by omega) (size r) room
  obtain ⟨old,l,e,cc,eq,space,lim⟩ := history y (g:=g) (by omega) r room
  refine ⟨⟨j,b+d,b+d+l.total,max (b+d) l.peak,max d l.longestRead,l.answers⟩,
    ?_,q,cc,x,?_,Nat.max_le.mpr ⟨old,space⟩,Nat.max_le.mpr ⟨cost,lim⟩,bundled q cc r⟩
  · simp [drive,initial a (g:=g) (by omega),h,e]
  · change width*(b+d+l.total) ≤ _
    rw [eq]
    exact m

end Driver
end Two.Ordered
