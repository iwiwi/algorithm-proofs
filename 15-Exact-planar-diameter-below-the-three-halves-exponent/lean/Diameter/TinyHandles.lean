module

public import Diameter.TinyBlocks

@[expose] public section

/-!
# Terminal coverage, price range and seeding at a rim
-/

namespace Diameter.Tiny

open Planar.QCircuit Meter Search SeedArray

variable {V : Type} [Inhabited V] {G : Graph V} {d : Data V} {z t R n : Nat}
  {xs : List (Data V)} {a : World G xs} (q : Diameter.Quotient a.division n)

def site (vs : List V) (i : Nat) := vs[i]?.getD (vs.headD default)

theorem site_at (vs : List V) (i : Nat) (m : i < vs.length) : site vs i = vs[i] := by
  simp [site,m]

theorem visits {vs : List V} (e : vs ≠ []) (i : Nat) : site vs i ∈ vs := by
  by_cases h : i < vs.length
  · rw [site_at _ _ h]; exact List.getElem_mem _
  rw [site,List.getElem?_eq_none (Nat.le_of_not_gt h),Option.getD_none]
  cases vs
  · contradiction
  simp

theorem short (m : d ∈ xs) (b : d.Size z t R) :
    Memo.LocalPorts q (block q.label d).out t R (site d.ports) := by
  constructor
  · intro u h
    obtain ⟨e,p,v⟩ := h
    obtain ⟨x,s,y,r,rfl⟩ := (inBlock q.label _ _).mp p
    have hit (w) (g : w ∈ d.ports) (eq : q.label w = u) :
        ∃ j, j < t ∧ a.division.port (site d.ports j) ∧ q.label (site d.ports j) = u := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp g
      refine ⟨i,Nat.lt_of_lt_of_le hi b.ports,?_⟩
      rw [site_at _ _ hi]
      exact ⟨⟨_,m,g⟩,eq⟩
    exact v.elim (hit _ s) (hit _ r)
  intro j _
  by_cases e : d.ports = []
  · have eq : site d.ports j = site d.ports 0 := by simp [site,e]
    rw [eq];exact ⟨0,0,.nil _,.nil _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩
  have l := (a.valid _ m).support _ (visits e 0)
  have r := (a.valid _ m).support _ (visits e j)
  exact ⟨_,_,.one ⟨_,m,r,l,rfl⟩,.one ⟨_,m,l,r,rfl⟩,b.bound _ r _ l,b.bound _ l _ r⟩

theorem common (pos : ∀ x y c, G x y c → 0 ≤ c) (small : ∀ d ∈ xs, d.Size z t R) :
    Common q (blocks q.label xs).out t (t*t) R := by
  refine ⟨blocks_graph q pos,?_,?_⟩
  · intro j hj
    rw [blocks_size] at hj
    rw [fromBlock _ hj]
    exact (block_cost _ (small _ (List.getElem_mem hj))).2
  intro j hj
  rw [blocks_size] at hj
  rw [fromBlock _ hj]
  exact ⟨_,short q (List.getElem_mem hj) (small _ (List.getElem_mem hj))⟩

def request (label : V → Nat) (goal : Nat → V) (i : Nat) : Request :=
  ⟨i,[⟨0,label (goal i)⟩]⟩

omit [Inhabited V] in
theorem requested {goal : Nat → V} {i : Nat} (p : terminal xs (goal i)) :
    Lists q (goal i) (request q.label goal i).start := by
  constructor
  · intro b m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨goal i,⟨p,.inl ⟨p,rfl,rfl⟩⟩,rfl⟩
  rintro v c ⟨_,⟨_,rfl,rfl⟩|⟨no,_⟩⟩
  · exact List.mem_singleton_self _
  exact (no p).elim

end Diameter.Tiny
