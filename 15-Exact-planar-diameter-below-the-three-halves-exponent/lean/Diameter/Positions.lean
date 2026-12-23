module

public import Diameter.Layer

@[expose] public section

/-!
# Local numbering of a sparse list of vertices
-/

namespace Diameter.Positions

open Climb

abbrev Table := Trie (Option Nat)

variable {V : Type} {K : V → Nat} {T : Table} {xs : List V}
  {x y : V} {i j k : Nat}

def build (K : V → Nat) : Nat → List V → Meter Table
  | _, [] => ⟨.empty,1⟩
  | i, x::xs =>
    let t := build K (i+1) xs
    (t.out.put (K x) (some i)).add (2+t.work)

def find (K : V → Nat) (T : Table) (x : V) := T.key (K x)

theorem build_cost (key : Keys K k) (i : Nat) (xs : List V) :
    (build K i xs).work ≤ 1+xs.length*(k+3) := by
  induction xs generalizing i with
  | nil => simp [build]
  | cons x xs ih =>
    have := ih (i+1)
    have := (build K (i+1) xs).out.put_cost (some i) (key.size x)
    rw [build,Meter.add_work,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem find_cost (key : Keys K k) (T : Table) (x : V) :
    (find K T x).work ≤ k+1 := T.key_cost (key.size x)

theorem build_spec (key : Keys K k) (nd : xs.Nodup) (i : Nat) (x : V) (j : Nat) :
    (find K (build K i xs).out x).out = some j ↔ ∃ u, xs[u]? = some x ∧ j = i+u := by
  induction xs generalizing i with
  | nil =>
    rw [build,find,Trie.key_empty]
    change none = some j ↔ _
    simp
  | cons a xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rw [build,Meter.add_out,find,Trie.key_put]
    constructor
    · split
      next eq =>
        intro m
        exact ⟨0,by rw [key.one _ _ eq]; rfl,(Option.some.inj m).symm⟩
      next =>
        intro m
        obtain ⟨u,h,b⟩ := (ih nd _).mp m
        exact ⟨u+1,h,by omega⟩
    · rintro ⟨u,g,r⟩
      cases u with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at g
        subst x
        simp [r]
      | succ u =>
        rw [List.getElem?_cons_succ] at g
        have ne : K x ≠ K a :=
          fun t => miss (key.one _ _ t ▸ List.mem_of_getElem? g)
        rw [ite_eq_right ne]
        exact (ih nd _).mpr ⟨u,g,by omega⟩

def Ranks (K : V → Nat) (T : Table) (xs : List V) :=
  ∀ x j, (find K T x).out = some j ↔ xs[j]? = some x

theorem built (key : Keys K k) (nd : xs.Nodup) : Ranks K (build K 0 xs).out xs := by
  intro x j
  rw [build_spec key nd]
  simp

theorem Ranks.exists (q : Ranks K T xs) : (∃ i, (find K T x).out = some i) ↔ x ∈ xs := by
  rw [List.mem_iff_getElem?]; exact exists_congr (q x)

theorem Ranks.lt (q : Ranks K T xs) (e : (find K T x).out = some i) :
    i < xs.length := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp ((q _ _).mp e)
  exact h

theorem Ranks.mem (q : Ranks K T xs) (e : (find K T x).out = some i) :
    x ∈ xs := q.exists.mp ⟨i,e⟩

theorem Ranks.inv (q : Ranks K T xs) (e : (find K T x).out = some i) (v : V) :
    xs[i]?.getD v = x := by rw [(q _ _).mp e]; rfl

theorem Ranks.at_index (q : Ranks K T xs) (h : i < xs.length) (v : V) :
    (find K T (xs[i]?.getD v)).out = some i := by
  rw [q,List.getElem?_eq_getElem h]; rfl

end Diameter.Positions
