module

public import Diameter.Meter
public import Diameter.Sweep

@[expose] public section

/-!
# Running the rightmost scan over groups of rows

A group has an immutable local search index. A call to that index is
charged even if it fails and the group is discarded. The work bound
is additive in the numbers of groups and tests.
-/

namespace Diameter

/-- A search in [l,k). A success r denotes row r-1 and zero is failure. -/
def Rightmost (p : Nat → Bool) (l k r : Nat) :=
  r ≤ k ∧
  (∀ i, r = i+1 → l ≤ i ∧ p i = true) ∧
  (∀ i, l ≤ i → i < k → p i = true → i < r)

theorem Rightmost.whole {p : Nat → Bool} {k r : Nat}
    (h : Rightmost p 0 k r) : r = lastPass p k := by
  apply Nat.le_antisymm
  · cases r with
    | zero => exact Nat.zero_le _
    | succ j => exact lastPass_greatest (Nat.lt_of_succ_le h.1) (h.2.1 j rfl).2
  · have := lastPass_le p k
    cases e : lastPass p k with
    | zero => exact Nat.zero_le _
    | succ j => exact h.2.2 j (Nat.zero_le _) (by omega) (lastPass_pass e)

theorem Rightmost.hit {p : Nat → Bool} {l k r : Nat}
    (h : Rightmost p l k r) (hit : r ≠ 0) : Rightmost p 0 k r := by
  cases r with
  | zero => contradiction
  | succ j =>
    have := h.2.1 j rfl
    refine ⟨h.1,?_,?_⟩
    · intro i he
      exact ⟨Nat.zero_le _,(h.2.1 i he).2⟩
    · intro i _ ik pi
      by_cases li : l ≤ i
      · exact h.2.2 i li ik pi
      · omega

theorem Rightmost.miss {p : Nat → Bool} {l k r : Nat}
    (h : Rightmost p l k 0) (le : l ≤ k) (a : Rightmost p 0 l r) :
    Rightmost p 0 k r := by
  refine ⟨Nat.le_trans a.1 le,a.2.1,?_⟩
  intro i _ ik pi
  by_cases li : l ≤ i
  · have := h.2.2 i li ik pi
    omega
  exact a.2.2 i (Nat.zero_le _) (by omega) pi

namespace Grouped

variable {G T : Type}

structure Group (G : Type) where
  lo : Nat
  index : G

/-- The list begins with the group of greatest ranks. -/
abbrev Groups (G : Type) := List (Group G)

abbrev Search (G T : Type) := G → T → Nat → Meter Nat

/-- The query is restricted to a prefix by its last argument. -/
def find (ask : Search G T) (t : T) (k : Nat) : Groups G → Meter (Nat × Groups G)
  | [] => ⟨(0, []), 1⟩
  | g::gs =>
    let r := ask g.index t k
    if r.out = 0 then (find ask t g.lo gs).add (r.work + 1)
    else ⟨(r.out, g::gs), r.work + 1⟩

def scan (ask : Search G T) (k : Nat) (gs : Groups G) : List T → Meter Nat
  | [] => ⟨k,1⟩
  | t::ts =>
    let r := find ask t k gs
    (scan ask r.out.1 r.out.2 ts).add (r.work + 1)

/-- The interval for each group and the specification of its stored index.
The test list is fixed for the batch. Only these tests must be supported. -/
inductive Valid (ask : Search G T) (p : T → Nat → Bool) (ts : List T)
    (fee : Nat) : Groups G → Nat → Prop
  | nil : Valid ask p ts fee [] 0
  | cons {g gs k}
      (le : g.lo ≤ k)
      (serve : ∀ t ∈ ts, ∀ i, g.lo ≤ i → i ≤ k →
        Rightmost (p t) g.lo i (ask g.index t i).out ∧ (ask g.index t i).work ≤ fee)
      (tail : Valid ask p ts fee gs g.lo) :
      Valid ask p ts fee (g::gs) k

variable {ask : Search G T} {p : T → Nat → Bool} {ts : List T}
  {fee k : Nat} {gs : Groups G}

theorem find_spec (v : Valid ask p ts fee gs k) {t : T} (mem : t ∈ ts) :
    let r := find ask t k gs
    Rightmost (p t) 0 k r.out.1 ∧ Valid ask p ts fee r.out.2 r.out.1 ∧
      r.work + (fee+1)*r.out.2.length ≤ (fee+1)*(gs.length+1) := by
  induction v with
  | nil =>
    refine ⟨?_,.nil,?_⟩
    · simp [Rightmost,find]
    · simp [find]
  | @cons g gs k le serve tail ih =>
    obtain ⟨ok,hw⟩ := serve t mem k le (Nat.le_refl _)
    by_cases e : (ask g.index t k).out = 0
    · rw [e] at ok
      obtain ⟨pass,rest,time⟩ := ih
      simp only [find,e,ite_true,Meter.add_out,Meter.add_work,List.length_cons]
      refine ⟨ok.miss le pass,rest,?_⟩
      rw [Nat.mul_succ (fee+1) (gs.length+1)]
      omega
    · have low : g.lo ≤ (ask g.index t k).out := by
        generalize (ask g.index t k).out = z at *
        cases z with
        | zero => contradiction
        | succ j => have := ok.2.1 j rfl; omega
      simp only [find,e,ite_false,List.length_cons]
      refine ⟨ok.hit e,.cons low (fun x m i l u => serve x m i l (Nat.le_trans u ok.1)) tail,?_⟩
      rw [Nat.mul_succ (fee+1) (gs.length+1)]
      omega

theorem scan_spec {us : List T} (v : Valid ask p ts fee gs k) (sub : ∀ t ∈ us, t ∈ ts) :
    let r := scan ask k gs us
    r.out = sweep k (us.map p) ∧
      r.work ≤ 1 + (fee+1)*gs.length + (fee+2)*us.length := by
  induction us generalizing gs k with
  | nil => simp [scan,sweep]
  | cons t us ih =>
    obtain ⟨pass,rest,time⟩ := find_spec v (sub t (by simp))
    obtain ⟨ans,cost⟩ := ih rest (fun x h => sub x (List.mem_cons_of_mem t h))
    simp only [scan, Meter.add_out,Meter.add_work,List.map_cons,List.length_cons]
    constructor
    · rw [ans,pass.whole]
      rfl
    · rw [Nat.mul_succ] at time
      rw [Nat.mul_succ (fee+2)]
      omega

theorem scan_correct (v : Valid ask p ts fee gs k)
    (ord : (ts.map p).Pairwise Cross) :
    let r := scan ask k gs ts
    Best k (ts.map p) r.out ∧
      r.work ≤ 1 + (fee+1)*gs.length + (fee+2)*ts.length := by
  obtain ⟨id,cost⟩ := scan_spec (us := ts) v (fun _ h => h)
  exact ⟨id.symm ▸ sweep_correct _ _ ord,cost⟩

end Grouped

/-- Incorporating a fixed trial-value filter in every test. -/
def mask (active test : Nat → Bool) (i : Nat) := active i && test i

theorem Cross.masked (active : Nat → Bool) {p q : Nat → Bool} (h : Cross p q) :
    Cross (mask active p) (mask active q) := by
  intro i j ij pi pj qi
  have ⟨ai,b⟩ := Bool.and_eq_true_iff.mp qi
  have ⟨aj,a⟩ := Bool.and_eq_true_iff.mp pj
  have no : p i = false := by simpa [mask,ai] using pi
  exact Bool.and_eq_true_iff.mpr ⟨aj,h i j ij no a b⟩

theorem Cross.start (active p : Nat → Bool) : Cross active (mask active p) := by
  intro i j _ off _ on
  have := (Bool.and_eq_true_iff.mp on).1
  exact Bool.noConfusion (off.symm.trans this)

end Diameter
