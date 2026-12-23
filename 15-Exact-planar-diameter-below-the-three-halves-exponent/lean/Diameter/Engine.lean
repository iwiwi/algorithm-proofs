module

public import Diameter.Schedule

@[expose] public section

/-!
# The terminal search engine

One kernel operation incorporates a settled vertex at one incident
handle. The temporary state at that handle starts empty each search.
Its memo table survives for subsequent searches. Titles and potentials
in the correctness proof are ghost quantities.
-/

namespace Diameter.Search

open Meter Bid

variable {C T : Type} [Inhabited C] [Inhabited T]

abbrev Signal (C T : Type) := Nat → C → T → Bid → Meter (C × T × Option Bid)

structure Engine (C T : Type) where
  cache : Trie C
  localState : Trie T
  queue : Tour

namespace Engine

def beginWith (s : Trie C) : Engine C T := ⟨s,.empty,.empty⟩

def memo (s : Engine C T) (j : Nat) := (s.cache.key j).out
def slot (s : Engine C T) (j : Nat) := (s.localState.key j).out

def update (f : Signal C T) (h : Nat) (x : Bid) (j : Nat) (s : Engine C T) :
    Meter (Engine C T) :=
  let a := s.cache.key j
  let b := s.localState.key j
  let z := f j a.out b.out x
  let c := s.cache.put j z.out.1
  let r := s.localState.put j z.out.2.1
  let q := Tour.put z.out.2.2 h j s.queue
  ⟨⟨c.out,r.out,q.out⟩,a.work+b.work+z.work+c.work+r.work+q.work+2⟩

def visit (f : Signal C T) (h : Nat) (x : Bid) : List Nat → Engine C T → Meter (Engine C T)
  | [],s => ⟨s,1⟩
  | j::js,s => (update f h x j s).next (visit f h x js)

abbrev Jobs := Array (List Nat)

def jobs (a : Jobs) (v : Nat) := (read a v).out

def distribute (f : Signal C T) (h : Nat) (a : Jobs) (x : Bid) (s : Engine C T) :=
  (visit f h x (jobs a x.dst) s).add 2

structure Output (C : Type) where
  cache : Trie C
  labels : List Bid

/-- Settle the offered vertex and recurse. The list of returned bids is
in settlement order. Each vertex contributes one output record. -/
def loop (f : Signal C T) (h : Nat) (a : Jobs) :
    Nat → Bid → Engine C T → Meter (Output C)
  | 0,x,s =>
    let t := distribute f h a x s
    ⟨⟨t.out.cache,[x]⟩,t.work+1⟩
  | k+1,x,s =>
    let t := distribute f h a x s
    let r := loop f h a k (t.out.queue.first.getD default) t.out
    ⟨⟨r.out.cache,x::r.out.labels⟩,t.work+r.work+2⟩

def run (f : Signal C T) (h : Nat) (a : Jobs) (n : Nat) (s : Trie C) :=
  (loop f h a n ⟨0,n⟩ (beginWith s)).add 1

end Engine

def wealth (bank : Nat → C → Nat) (s : Trie C) : Nat → Nat
  | 0 => 0
  | k+1 => wealth bank s k + bank k (s.key k).out

theorem wealth_put {j k : Nat} (h : j < k) (bank : Nat → C → Nat) (s : Trie C) (c : C) :
    wealth bank (s.put j c).out k + bank j (s.key j).out =
    wealth bank s k + bank j c := by
  have no (m : Nat) (le : m ≤ j) :
      wealth bank (s.put j c).out m = wealth bank s m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [wealth,wealth,Trie.other _ _ (by omega),ih (by omega)]
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wealth,wealth]
    by_cases e : k = j
    · subst k
      rw [Trie.same,no _ (Nat.le_refl _)]
      omega
    rw [Trie.other _ _ e]
    have := ih (by omega)
    omega

/-- A single well-formed incidence list per vertex. Storage addresses
are explicit, so a queue update has a concrete path length. -/
structure Indexed (g : Network) (a : Engine.Jobs) (h n : Nat) : Prop where
  cap : ∀ j e, e ∈ g j → j < 2^h
  index : ∀ v, v ≤ n → ∀ j, j ∈ Engine.jobs a v ↔ Touch (g j) v
  once : ∀ v, v ≤ n → (Engine.jobs a v).Nodup

/-- Local invariant and work obligations for a kernel. For the uncached
implementation the bank is zero. For the cached implementation it pays
once for computing each new prefix. -/
structure Law (g : Network) (n h : Nat) (d : Nat → Int) (f : Signal C T)
    (beg : Nat → C → Prop) (bank : Nat → C → Nat) (fee : Nat) where
  current : Nat → List Bid → C → T → Prop
  start : ∀ j, j < 2^h → ∀ c, beg j c → current j [] c default
  idle : ∀ j, j < 2^h → ∀ x xs c t, ¬Touch (g j) x.dst →
    current j xs c t → current j (x::xs) c t
  step : ∀ j, j < 2^h → ∀ x xs c t, Touch (g j) x.dst → History d n (x::xs) →
    current j xs c t →
      let z := f j c t x
      current j (x::xs) z.out.1 z.out.2.1 ∧
      Bid.Best (Offer (g j) (x::xs)) z.out.2.2 ∧
      z.work + bank j c ≤ fee + bank j z.out.1

end Diameter.Search
