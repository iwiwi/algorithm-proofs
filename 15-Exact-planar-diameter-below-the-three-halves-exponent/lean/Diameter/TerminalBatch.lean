module

public import Diameter.CachedSearch

@[expose] public section

/-!
# A batch of shortest-path computations on the same cliques

Every query supplies its own seed handles and vertex incidence lists.
The prefix of the array consists of references to the common blocks.
The driver retains that part of the cache. The charge for all misses
depends on the common blocks and the dimension bound only.
-/

namespace Diameter.Search.Memo

open Engine Bid Planar.Credit

structure Input where
  goal : Nat
  blocks : Array Block
  incidence : Jobs
  deriving Inhabited

structure Output where
  last : Trie Cache
  results : List (List Bid)

def batch (fixed n h : Nat) : List Input → Trie Cache → Meter Output
  | [],s => ⟨⟨s,[]⟩,1⟩
  | q::qs,s =>
    let z := Engine.run (signal fixed q.blocks) h q.incidence n s
    let r := batch fixed n h qs z.out.cache
    ⟨⟨r.out.last,z.out.labels::r.out.results⟩,z.work+r.work+2⟩

def Actual (n : Nat) (d : Nat → Int) (ys : List Bid) :=
  (ys.map Bid.dst).Perm (List.range (n+1)) ∧ ∀ y ∈ ys, y.cost = d y.dst

inductive Answers (n : Nat) (d : Input → Nat → Int) : List Input → List (List Bid) → Prop
  | nil : Answers n d [] []
  | cons {q y qs ys} : Actual n (d q) y → Answers n d qs ys →
      Answers n d (q::qs) (y::ys)

def expense (n h w : Nat) (q : Input) := Law.charge q.incidence n h (fee w) + 2

variable {fixed n h m K W w : Nat} {g : Network} {qs : List Input} {s : Trie Cache}
  {sets : Nat → List (List Bid)} {d : Input → Nat → Int}

structure Prepared (fixed n h m K W w : Nat) (g : Network) (sets : Nat → List (List Bid))
    (d : Input → Nat → Int) (qs : List Input) : Prop where
  lengths : ∀ j, j < 2^h → j < fixed → (sets j).length ≤ K
  indexed : ∀ q ∈ qs, Indexed (load q.blocks) q.incidence h n
  labels : ∀ q ∈ qs, Labels (load q.blocks) n (d q)
  shared : ∀ q ∈ qs, ∀ j, j < fixed → load q.blocks j = g j
  valid : ∀ q ∈ qs, Valid fixed n h m K W w q.blocks sets (d q)

theorem Prepared.tail {q : Input} (v : Prepared fixed n h m K W w g sets d (q::qs)) :
    Prepared fixed n h m K W w g sets d qs :=
  ⟨v.lengths,fun t u => v.indexed t (List.mem_cons_of_mem q u),
    fun t u => v.labels t (List.mem_cons_of_mem q u),
    fun t u => v.shared t (List.mem_cons_of_mem q u),
    fun t u => v.valid t (List.mem_cons_of_mem q u)⟩

theorem batch_spec (v : Prepared fixed n h m K W w g sets d qs)
    (ready : Law.Ready s h (known fixed g sets)) :
    let r := batch fixed n h qs s
    Law.Ready r.out.last h (known fixed g sets) ∧ Answers n d qs r.out.results ∧
    r.work+wealth (bank fixed m) s (2^h) ≤
      1+total (expense n h w) qs+wealth (bank fixed m) r.out.last (2^h) := by
  induction qs generalizing s with
  | nil => exact ⟨ready,.nil,by simp [batch,total]⟩
  | cons q qs ih =>
    have shared := v.shared q (by simp)
    have old : Law.Ready s h (known fixed (load q.blocks) sets) := by
      intro j hj hit
      rw [shared _ hit]
      exact ready _ hj hit
    obtain ⟨r,perm,e,p⟩ := run_spec (v.valid q (by simp)) (v.indexed q (by simp))
      (v.labels q (by simp)) old
    let z := Engine.run (signal fixed q.blocks) h q.incidence n s
    have fresh : Law.Ready z.out.cache h (known fixed g sets) := by
      intro j hj hit
      rw [←shared j hit]
      exact r _ hj hit
    obtain ⟨done,answers,cost⟩ := ih v.tail fresh
    simp only [batch,total,expense]
    exact ⟨done,.cons ⟨perm,e⟩ answers,by dsimp only [z] at cost; omega⟩

def execute (fixed n h : Nat) (qs : List Input) := batch fixed n h qs .empty

theorem execute_spec (v : Prepared fixed n h m K W w g sets d qs) :
    let r := execute fixed n h qs
    Answers n d qs r.out.results ∧
    r.work ≤ 1+total (expense n h w) qs + fixed*(missPrice m*K) := by
  have start : Law.Ready .empty h (known fixed g sets) := by
    intro j _ _
    rw [Trie.key_empty]
    exact initial _ _
  obtain ⟨endCache,res,cost⟩ := batch_spec v start
  have final := wealth_bound (m:=m) endCache v.lengths (Nat.le_refl _)
  have := Nat.mul_le_mul_right (missPrice m*K) (Nat.min_le_right (2^h) fixed)
  exact ⟨res,by dsimp only [execute]; omega⟩

end Diameter.Search.Memo
