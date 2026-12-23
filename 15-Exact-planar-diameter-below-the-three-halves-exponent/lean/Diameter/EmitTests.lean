module

public import Diameter.SortUnique

@[expose] public section

/-!
# Expanding linear-size neighbor lists into tests on small blocks

All the small blocks of a neighbor are read once per occurrence of
its edge. Repeated edges are allowed, and records outside the range
of block indices are ignored.
-/

namespace Diameter.Cuts.Frame

open Fan Meter Planar.QCircuit Planar.Credit Envelope Names

variable {b m n k s t l : Nat} {c : Cuts b m} {d : Cuts b n}
  (a : Frame c d) {es : Pairs} {p : Placement b l}

abbrev Children (m n : Nat) := Fin m → List (Fin n)

structure Grouping (a : Frame c d) (g : Children m n) (t : Nat) : Prop where
  mem : ∀ i j, j ∈ g i ↔ a.parent j = i
  length : ∀ i, (g i).length ≤ t

def children := Scatter.build (Index.fin m) a.parent (Index.fin n).list

theorem children_spec (big : Aligned p (s*t) c) (small : Aligned p s d)
    (pos : 0 < t) (cap : m ≤ 2^k) :
    Grouping a a.children.out t ∧ a.children.work ≤ Scatter.fee m k n := by
  have h (i j) : j ∈ a.children.out i ↔ a.parent j = i := by
    rw [children,Scatter.mem,and_iff_right ((Index.fin n).all _)]
  refine ⟨⟨h,?_⟩,?_⟩
  · intro i
    apply many big small pos (i:=i)
    · rw [children,Scatter.atKey]
      exact (Index.fin n).unique.filter _
    intro j m
    exact a.big.owns.mp ((h _ _).mp m)
  simpa only [children,Index.length] using
    Scatter.cost cap (Index.fin m) a.parent (Index.fin n).list

variable {a} {g : Children m n}

abbrev Item (m n : Nat) := Fin m × Fin n

def both (es : Pairs) := es ++ es.map Prod.swap

theorem edge (es : Pairs) (x y : Nat) : (x,y) ∈ both es ↔ Adj es x y := by
  simp [both,Adj];grind

def emit (g : Children m n) (e : Nat × Nat) : Meter (List (Item m n)) :=
  if h : e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 then
    let ys := g ⟨e.2,h.2.1⟩
    ⟨ys.map (fun j => (⟨e.1,h.1⟩,j)),4+2*ys.length⟩
  else ⟨[],4⟩

def spread (g : Children m n) (es : Pairs) := gatherAll (both es) (emit g)

def board (g : Children m n) (es : Pairs) : Meter (Fin m → List (Item m n)) :=
  let z := spread g es
  (Scatter.build (Index.fin m) Prod.fst z.out).add (z.work+3*es.length+2)

structure Neighbors (a : Frame c d) (es : Pairs) (h : Fin m → List (Item m n)) (t : Nat) :
    Prop where
  mem : ∀ i j, j ∈ h i ↔ j.1 = i ∧ a.parent j.2 ≠ i ∧ Adj es i.val (a.parent j.2).val
  count : total (fun i => (h i).length) (Index.fin m).list ≤ t*(2*es.length)

theorem located (q : Grouping a g t) (es : Pairs) (i : Fin m) (j : Fin n) :
    (i,j) ∈ (spread g es).out ↔ a.parent j ≠ i ∧ Adj es i.val (a.parent j).val := by
  rw [spread,gatherAll_mem,←edge es]
  constructor
  · rintro ⟨⟨x,y⟩,m,h⟩
    rw [emit] at h
    split at h
    next ok =>
      dsimp only at h ok
      obtain ⟨u,inY,id⟩ := List.mem_map.mp h
      cases id
      rw [(q.mem ..).mp inY]
      exact ⟨fun e => ok.2.2 (congrArg Fin.val e.symm),m⟩
    contradiction
  rintro ⟨ne,adj⟩
  have u : i.val ≠ (a.parent j).val := fun e => ne (Fin.ext e.symm)
  refine ⟨_,adj,?_⟩
  rw [emit,dite_eq_left (And.intro i.isLt (And.intro (a.parent j).isLt u))]
  exact List.mem_map.mpr ⟨j,(q.mem ..).mpr rfl,rfl⟩

def boardCost (m t k z : Nat) :=
  1+(3+(4+2*t)+t)*(2*z)+3*z+2+Scatter.fee m k (t*(2*z))

theorem board_spec (q : Grouping a g t) (cap : m ≤ 2^k) (es : Pairs) :
    Neighbors a es (board g es).out t ∧ (board g es).work ≤ boardCost m t k es.length := by
  have cost (e) : (emit g e).work ≤ 4+2*t ∧ (emit g e).out.length ≤ t := by
    rw [emit]
    split
    next h =>
      have := q.length ⟨e.2,h.2.1⟩
      simp only [List.length_map]
      omega
    simp
  obtain ⟨w,l⟩ := gatherAll_cost (xs:=both es) (f:=emit g)
    (fun e _ => (cost e).1) (fun e _ => (cost e).2)
  rw [show (both es).length = 2*es.length by simp [both,Nat.two_mul]] at w l
  refine ⟨⟨?_,Nat.le_trans (Scatter.unique _ _ _ (Index.fin m).unique) l⟩,?_⟩
  · rintro i ⟨u,j⟩
    simp only [board,Meter.add_out,Scatter.mem,located q]
    constructor
    · rintro ⟨⟨m,b⟩,rfl⟩;exact ⟨rfl,m,b⟩
    rintro ⟨rfl,m,b⟩;exact ⟨⟨m,b⟩,rfl⟩
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right w _) _)
    (Nat.le_trans (Scatter.cost cap _ _ _) (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _) _) _))

end Diameter.Cuts.Frame
