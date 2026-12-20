module

public import Interval.CompactRepair

@[expose] public section

namespace Interval.Live
open Direct
variable {τ : Domain}

/- A locator is a path-copied tree. For a prefix it indexes starts.
For a single batch it indexes finishes. A limit is one position
past the maximum, or bottom for the empty set. -/

def later (x y : Point τ) : Point τ := if x.lt y then y else x

variable {X : Times τ} {x y : Point τ}

theorem later_ok (hx : x.Low X) (hy : y.Low X) :
    (later x y).Low X ∧ (later x y).val X = max (x.val X) (y.val X) := by
  simp only [later,Point.lt_iff hx.ok hy.ok]
  split
  · exact ⟨hy,by omega⟩
  · exact ⟨hx,by omega⟩

inductive Locator (τ : Domain) where
  | blank
  | job (limit finish : Point τ)
  | node (limit fence : Point τ) (l r : Locator τ)
deriving Inhabited

namespace Locator

def limit : Locator τ → Point τ
  | .blank => .bot
  | .job p _ | .node p .. => p

def one (fin : Bool) (i : Job τ.T) : Locator τ :=
  .job (Point.center (if fin then i.r else i.l)).next (.center i.r)

def fork (k : Point τ) (l r : Locator τ) : Locator τ :=
  .node (later l.limit r.limit) k l r

def key (fin : Bool) (i : Job) := if fin then i.r else i.l

def first (fin : Bool) (p : Pool) (x : Nat) :=
  (p.find? (fun i => decide (x ≤ key fin i))).map Job.r

/-- The second projection counts recursive node inspections. -/
def find (x : Point τ) : Locator τ → Option (Point τ) × Nat
  | .blank => (none,1)
  | .job y t => (if x.lt y then some t else none,1)
  | .node _ _ l r =>
    let h := if x.lt l.limit then find x l else find x r
    (h.1,h.2+1)

def before (y : Point τ) : Locator τ → Point τ × Nat
  | .blank => (.bot,1)
  | .job x t => (if t.lt y then x else .bot,1)
  | .node _ k l r =>
    if k.lt y then
      let h := before y r
      (later l.limit h.1,h.2+1)
    else
      let h := before y l
      (h.1,h.2+1)

inductive Holds (X : Times τ) (fin : Bool) : Pool → Locator τ → Prop where
  | nil : Holds X fin [] .blank
  | job {i : Job τ.T} (hi : Known X i) : Holds X fin [num X i] (one fin i)
  | fork {l r : Pool} {s t : Locator τ} {k : Point τ} (ok : k.Ok X)
      (ord : Ends (k.val X) l) (lo : Starts (k.val X) r)
      (le : Holds X fin l s) (re : Holds X fin r t) :
      Holds X fin (l++r) (fork k s t)

def depth : Locator τ → Nat
  | .blank | .job .. => 0
  | .node _ _ l r => max l.depth r.depth + 1

variable {fin : Bool} {p q : Pool} {t : Locator τ} {i : Job τ.T}

theorem single_limit (h : Known X i) (fin : Bool) :
    (one fin i).limit.Low X ∧ (one fin i).limit.val X = key fin (num X i) + 1 := by
  have start : (Point.center i.l).Real X := ⟨h.1,rfl⟩
  cases fin <;> simp only [one,limit,key,Bool.false_eq_true,if_false,if_true,h.coords.1,h.coords.2]
  · exact start.next_low
  · exact h.real.next_low

theorem Holds.maximum (h : Holds X fin p t) :
    t.limit.Low X ∧ ∀ z, t.limit.val X ≤ z ↔ ∀ i ∈ p, key fin i < z := by
  induction h with
  | nil => simp [limit,Point.Low,Point.val]
  | job hi =>
    have top := single_limit hi fin
    exact ⟨top.1,fun z => by rw [top.2]; simp [Nat.succ_le_iff]⟩
  | fork _ _ _ _ _ il ir =>
    have top := later_ok il.1 ir.1
    exact ⟨top.1,fun z => by
      rw [Locator.fork,limit,top.2,Nat.max_le,il.2,ir.2,List.forall_mem_append]⟩

theorem find_time (t : Locator τ) (x : Point τ) : (find x t).2 ≤ t.depth+1 := by
  induction t with
  | blank | job => exact Nat.le_refl _
  | node _ _ l r il ir => simp only [find,depth]; split <;> omega

theorem before_time (t : Locator τ) (y : Point τ) : (before y t).2 ≤ t.depth+1 := by
  induction t with
  | blank | job => exact Nat.le_refl _
  | node _ _ l r il ir => simp only [before,depth]; split <;> simp only <;> omega

theorem first_none {z : Nat} : first fin p z = none ↔ ∀ i ∈ p, key fin i < z := by
  simp [first, List.find?_eq_none]

theorem first_cat (p q : Pool) (z : Nat) :
    first fin (p++q) z = (first fin p z).or (first fin q z) := by
  simp only [first,List.find?_append]
  cases p.find? (fun i => decide (z ≤ key fin i)) <;> rfl

def Matches (X : Times τ) (y : Option Nat) (v : Option (Point τ)) :=
  v.map (Point.val X) = y ∧ ∀ k ∈ v, k.Real X

theorem Holds.find_ok (h : Holds X fin p t) (ok : x.Ok X) :
    Matches X (first fin p (x.val X)) (find x t).1 := by
  induction h with
  | nil => exact ⟨rfl, by simp [find]⟩
  | @job i hi =>
    have top := single_limit hi fin
    change Matches _ _ (if x.lt (one fin i).limit then some (Point.center i.r) else none)
    simp only [Point.lt_iff ok top.1.ok,top.2,Nat.lt_succ_iff]
    split
    next hit =>
      refine ⟨?_, fun k hk => ?_⟩
      · simp [first, hit,hi.coords.2,coord]
      · cases hk; exact hi.real
    next miss => exact ⟨by simp [first,miss],by simp⟩
  | @fork l r s t k _ _ _ le _ il ir =>
    have hlt := le.maximum
    simp only [Locator.fork,find,Point.lt_iff ok hlt.1.ok,first_cat]
    split
    next yes =>
      have hit : first fin l (x.val X) ≠ none :=
        mt first_none.mp (mt (hlt.2 _).mpr (Nat.not_le.mpr yes))
      cases e : first fin l (x.val X) with
      | none => contradiction
      | some v => rw [e] at il; exact il
    next no =>
      rw [first_none.mpr ((hlt.2 _).mp (Nat.not_lt.mp no))]
      exact ir

theorem Holds.before_ok (h : Holds X fin p t) (ok : y.Ok X) :
    (before y t).1.Low X ∧ ∀ z,
      (before y t).1.val X ≤ z ↔ ∀ i ∈ p, i.r < y.val X → key fin i < z := by
  induction h with
  | nil => simp [before,Point.Low,Point.val]
  | @job i hi =>
    have top := single_limit hi fin
    change (if (Point.center i.r).lt y then (one fin i).limit else Point.bot).Low X ∧
      ∀ z, (if (Point.center i.r).lt y then (one fin i).limit else Point.bot).val X ≤ z ↔ _
    simp only [Point.lt_iff hi.real.low.ok ok,← show (num X i).r = (Point.center i.r).val X from hi.coords.2]
    split
    next hit => exact ⟨top.1, fun z => by simp [top.2,hit,Nat.succ_le_iff]⟩
    next no => simp [no]; simp [Point.Low,Point.val]
  | @fork l r s t k pivot ord lo le _ il ir =>
    simp only [Locator.fork,before,Point.lt_iff pivot ok]
    split
    next yes =>
      have top := later_ok le.maximum.1 ir.1
      refine ⟨top.1,fun z => ?_⟩
      simp only [top.2,Nat.max_le,le.maximum.2,ir.2,List.forall_mem_append]
      exact and_congr_left fun _ => ⟨fun u i m _ => u i m,
        fun u i m => u i m (Nat.lt_of_le_of_lt (ord i m) yes)⟩
    next no =>
      refine ⟨il.1,fun z => ?_⟩
      simp only [il.2,List.forall_mem_append]
      exact (and_iff_left (show ∀ i ∈ r, i.r < y.val X → key fin i < z by
        intro i m hi; have := lo i m; omega)).symm

end Locator
end Interval.Live
