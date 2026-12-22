module
public import Reach.Expansion

@[expose] public section

/-! Executable stack search. Count one unit per pop and one per outgoing
entry scanned. Marks are treated as an indexed table in this cost model.
Lean represents a table by a function, which is not a RAM implementation. -/
namespace Reach.Search
variable {V : Type} [DecidableEq V]

structure State (V : Type) where
  pending : List V
  seen : V → Bool
  spent : Nat

def start (x : V) : State V := ⟨[x],fun _ => false,0⟩

def set (f : V → Bool) (x : V) := fun y => if y = x then true else f y

def pop (adj : V → List V) (s : State V) : State V :=
  match s.pending with
  | [] => s
  | x::L =>
    if s.seen x then ⟨L,s.seen,s.spent+1⟩
    else ⟨adj x ++ L,set s.seen x,s.spent+1+(adj x).length⟩

def run (adj : V → List V) : Nat → State V → State V
  | 0, s => s
  | k+1, s => run adj k (pop adj s)

def edge (adj : V → List V) : Rel V := fun x y => y ∈ adj x

def inPlay (s : State V) (x : V) := s.seen x = true ∨ x ∈ s.pending

structure Inv (adj : V → List V) (root : V) (s : State V) : Prop where
  self : inPlay s root
  sound : ∀ v, inPlay s v → Path (edge adj) root v
  border : ∀ v w, s.seen v = true → edge adj v w → inPlay s w

variable {adj : V → List V} {s : State V} {root : V}

omit [DecidableEq V] in
theorem initial (adj : V → List V) (x : V) : Inv adj x (start x) where
  self := .inr (by simp [start])
  sound := by
    intro v h
    simp [inPlay,start] at h
    subst v
    exact .nil
  border := by simp [start]

theorem grows (adj : V → List V) (s : State V) (x : V) (h : inPlay s x) :
    inPlay (pop adj s) x := by
  cases s with
  | mk list seen spent =>
    cases list with
    | nil => exact h
    | cons v L =>
      cases sv : seen v <;> by_cases eq : x = v <;>
        simp_all [inPlay,pop,set] <;> grind

theorem Inv.progress (h : Inv adj root s) : Inv adj root (pop adj s) where
  self := grows _ _ _ h.self
  sound := by
    cases s with
    | mk list seen spent =>
      cases list with
      | nil => exact h.sound
      | cons x L =>
        intro v a
        have sx := h.sound x (.inr (by simp))
        cases sv : seen x with
        | true =>
          apply h.sound v
          simp [inPlay,pop,sv] at a
          exact a.imp_right (fun m => List.mem_cons_of_mem _ m)
        | false =>
          by_cases eq : v = x
          · subst v; exact sx
          simp [inPlay,pop,set,sv,eq] at a
          rcases a with st|e|inL
          · exact h.sound v (.inl st)
          · exact sx.step e
          · exact h.sound v (.inr (List.mem_cons_of_mem _ inL))
  border := by
    intro v w seen e
    by_cases old : s.seen v = true
    · exact grows _ _ _ (h.border _ _ old e)
    cases s with
    | mk list table spent =>
      cases list with
      | nil => exact False.elim (old seen)
      | cons x L =>
        cases f : table x with
        | true => exact False.elim (old (by simpa [pop,f] using seen))
        | false =>
          have ne : table v ≠ true := old
          have eq : v = x := by
            by_cases a : v = x
            · exact a
            exact False.elim (ne (by simpa [pop,f,set,a] using seen))
          subst v
          exact .inr (by simp [pop,f,show w ∈ adj x from e])

def left (adj : V → List V) (seen : V → Bool) : List V → Nat
  | [] => 0
  | x :: L => (if seen x then 0 else (adj x).length) + left adj seen L

def energy (adj : V → List V) (U : List V) (s : State V) :=
  s.pending.length + 2*left adj s.seen U

theorem decrease (adj : V → List V) (f : V → Bool) (x : V) (U : List V) :
    left adj (set f x) U ≤ left adj f U := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons v L ih =>
    by_cases eq : v = x
    · subst v; simp [left,set] at *; omega
    · simp only [left,set,ite_eq_right eq] at *
      omega

theorem charge (adj : V → List V) (f : V → Bool) {x : V} (miss : f x = false)
    {U : List V} (member : x ∈ U) :
    left adj (set f x) U + (adj x).length ≤ left adj f U := by
  induction U with
  | nil => contradiction
  | cons v L ih =>
    by_cases eq : v = x
    · subst v
      have := decrease adj f x L
      rw [left,left]
      simp only [set,miss,ite_true,ite_false,Bool.false_eq_true] at *
      omega
    · have := ih ((List.mem_cons.mp member).resolve_left (Ne.symm eq))
      simp only [left,set,ite_eq_right eq] at *
      omega

theorem step_cost (adj : V → List V) (U : List V) (all : ∀ v, adj v ≠ [] → v ∈ U) (s : State V) :
    let t := pop adj s
    energy adj U t + t.spent ≤ energy adj U s + s.spent ∧
    (s.pending ≠ [] → energy adj U t < energy adj U s) := by
  cases s with
  | mk L f z =>
    cases L with
    | nil => simp [pop]
    | cons x todo =>
      cases a : f x with
      | true => simp [pop,a,energy]; omega
      | false =>
        have bill : left adj (set f x) U + (adj x).length ≤ left adj f U := by
          by_cases zero : adj x = []
          · rw [zero]
            exact decrease adj f x U
          exact charge adj f a (all x zero)
        simp [pop,a,energy]
        omega

theorem finish (U : List V) (all : ∀ v, adj v ≠ [] → v ∈ U) {k : Nat}
    (h : Inv adj root s) (fuel : energy adj U s ≤ k) :
    let t := run adj k s
    Inv adj root t ∧ t.pending = [] ∧ t.spent ≤ energy adj U s + s.spent := by
  induction k generalizing s with
  | zero =>
    have no : s.pending = [] := by
      unfold energy at fuel
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨h,no,Nat.le_add_left _ _⟩
  | succ k ih =>
    obtain ⟨bill,drops⟩ := step_cost adj U all s
    by_cases done : s.pending = []
    · have stop : ∀ m, run adj m s = s := by
        intro m
        induction m with
        | zero => rfl
        | succ m h => simpa [run,pop,done] using h
      dsimp only
      rw [stop]
      exact ⟨h,done,Nat.le_add_left _ _⟩
    · have lt := drops done
      obtain ⟨inv,no,le⟩ := ih h.progress (by omega)
      exact ⟨inv,no,Nat.le_trans le bill⟩

def dfs (adj : V → List V) (U : List V) (r : V) :=
  run adj (1+2*left adj (fun _ => false) U) (start r)

theorem correct (adj : V → List V) (U : List V) (all : ∀ v, adj v ≠ [] → v ∈ U) (root : V) :
    let t := dfs adj U root
    t.spent ≤ 1+2*left adj (fun _ => false) U ∧
    ∀ y, t.seen y = true ↔ Path (edge adj) root y := by
  let t := dfs adj U root
  obtain ⟨h,no,bill⟩ := finish U all (initial adj root) (Nat.le_refl _)
  have marked (x : V) (p : inPlay t x) : t.seen x = true :=
    p.resolve_right (by change t.pending = [] at no; rw [no]; simp)
  refine ⟨bill,?_⟩
  intro y
  constructor
  · exact fun a => h.sound _ (.inl a)
  · intro path
    induction path with
    | nil => exact marked _ h.self
    | step _ e ih => exact marked _ (h.border _ _ ih e)

end Reach.Search
