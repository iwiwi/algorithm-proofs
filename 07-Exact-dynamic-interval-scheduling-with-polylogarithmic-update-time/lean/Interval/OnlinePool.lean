module

public import Interval.LayoutTheorem

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

/-- Pool representation. Only two words are needed at the root.
There is no scan or initialization of unused positions. -/
structure PoolState where
  top : Nat
  free : List Nat

def issue (p : PoolState) : Nat × PoolState :=
  match p.free with
  | [] => (p.top,⟨p.top+1,[]⟩)
  | k::ks => (k,⟨p.top,ks⟩)

def release (p : PoolState) (i : Nat) : PoolState := ⟨p.top,i::p.free⟩

structure PoolOk (n : Nat) (p : PoolState) (live : List Nat) : Prop where
  high : p.top ≤ n
  cover : (p.free ++ live).Perm (List.range p.top)

variable {n i : Nat} {p : PoolState} {xs ys : List Nat}

theorem vacant (n : Nat) : PoolOk n ⟨0,[]⟩ [] :=
  ⟨Nat.zero_le _,List.Perm.refl _⟩

theorem PoolOk.length (ok : PoolOk n p xs) : p.free.length + xs.length = p.top := by
  simpa only [List.length_append,List.length_range] using ok.cover.length_eq

theorem PoolOk.live (ok : PoolOk n p xs) : xs.Nodup ∧ xs.length ≤ n ∧ ∀ k ∈ xs, k < n := by
  have cover := ok.cover
  have unique := (List.nodup_append.mp (cover.symm.nodup List.nodup_range)).2.1
  refine ⟨unique,by have := ok.high; have := ok.length; omega,?_⟩
  intro k mem
  have key := cover.subset (List.mem_append.mpr (.inr mem))
  exact Nat.lt_of_lt_of_le (List.mem_range.mp key) ok.high

theorem PoolOk.available (ok : PoolOk n p xs) (space : xs.length < n) :
    (issue p).1 < n ∧ (issue p).1 ∉ xs ∧ PoolOk n (issue p).2 ((issue p).1::xs) := by
  have le := ok.high
  have len := ok.length
  have eq := ok.cover
  unfold issue
  cases ans : p.free with
  | nil =>
    rw [ans,List.nil_append] at eq
    rw [ans,List.length_nil,Nat.zero_add] at len
    have less : p.top < n := len ▸ space
    refine ⟨less,?_,less,?_⟩
    · intro hit
      exact (Nat.lt_irrefl p.top) (List.mem_range.mp (eq.subset hit))
    · change (p.top::xs).Perm (List.range (p.top+1))
      rw [List.range_succ]
      exact (eq.cons p.top).trans (List.perm_append_comm (l₁:=[p.top]))
  | cons k ks =>
    rw [ans,List.cons_append] at eq
    have unique := List.nodup_cons.mp (eq.symm.nodup List.nodup_range)
    have small := List.mem_range.mp (eq.subset (List.mem_cons_self ..))
    exact ⟨Nat.lt_of_lt_of_le small le,fun h => unique.1 (List.mem_append.mpr (.inr h)),
      le,List.perm_middle.trans eq⟩

theorem PoolOk.give (ok : PoolOk n p xs) (pop : (i::ys).Perm xs) :
    PoolOk n (release p i) ys := by
  refine ⟨ok.high,?_⟩
  rw [release]
  simp only [List.cons_append]
  exact List.perm_middle.symm.trans ((pop.append_left _).trans ok.cover)

end Online
end Engine
end Interval.Live
