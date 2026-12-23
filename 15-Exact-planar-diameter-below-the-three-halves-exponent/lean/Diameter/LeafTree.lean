module

public import Diameter.LeafOrder
public import Diameter.RootMetric

@[expose] public section

namespace Diameter.Attach

open Planar.QCircuit Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f m : Nat}
  {w : D → Int} {p : D → Option (Fin m)} {g : Fin m → D}
  {ord : Dart D m → Nat}

def weights (w : D → Int) : Dart D m → Int
  | .inl d => w d
  | .inr _ => 1

variable (P : Paths (extend A p g) (weights w) ord) (i : Fin m)

theorem pos (s x : Node V m) (ne : x ≠ s) : 0 < P.dist s x := by
  have h := P.cost s x ne
  have positive := P.pos ((P.tree s).pick x)
  have lo := (P.real s ((P.tree s).parent x)).1.nonnegative (by
    rintro _ _ _ ⟨d,_,_,rfl⟩
    exact Int.le_of_lt (P.pos d))
  omega

theorem edge_exact (x : V) (j : Fin m)
    (e : (P.tree (.inr i)).pick (.inl x) = edge j) : j = i ∧ x = A.vertex (g i) := by
  have o := (P.tree (.inr i)).origin (.inl x)
  rw [e] at o
  have h := (leaves A p g).next P (s:=.inr i) (x:=.inl x) (by simp)
  unfold Layout.Tree.parent at h
  rw [e] at h
  change Sum.inr j = (Sum.inr i : Node V m) ∨ true = false at h
  have same := Sum.inr.inj (h.resolve_right (by decide))
  subst j
  exact ⟨rfl,Sum.inl.inj o.symm⟩

theorem start :
    (P.tree (.inr i)).pick (.inl (A.vertex (g i))) = edge i := by
  have le := P.last (.inr i) (edge i)
  change P.dist (.inr i) (.inl (A.vertex (g i))) ≤ P.dist (.inr i) (.inr i) + 1 at le
  rw [P.real.self] at le
  have eq := P.cost (.inr i) (.inl (A.vertex (g i))) (by simp)
  have o := (P.tree (.inr i)).origin (.inl (A.vertex (g i)))
  unfold Layout.Tree.parent at eq
  cases t : (P.tree (.inr i)).pick (.inl (A.vertex (g i))) with
  | inl d =>
    rw [t] at eq
    have diff : (extend A p g).End (.inl d) ≠ .inr i := by simp [Layout.End,extend]
    have := pos P _ _ diff
    have := P.pos (.inl d)
    omega
  | inr pair =>
    obtain ⟨j,_|_⟩ := pair
    · rw [(edge_exact P i _ j t).1]; rfl
    rw [t] at o
    contradiction

theorem old (x : V) (ne : x ≠ A.vertex (g i)) :
    ∃ d : D, (P.tree (.inr i)).pick (.inl x) = .inl d := by
  have o := (P.tree (.inr i)).origin (.inl x)
  cases t : (P.tree (.inr i)).pick (.inl x) with
  | inl d => exact ⟨_,rfl⟩
  | inr pair =>
    obtain ⟨j,_|_⟩ := pair
    · exact (ne (edge_exact P i _ j t).2).elim
    rw [t] at o
    contradiction

def pick (x : V) := origin g ((P.tree (.inr i)).pick (.inl x))

theorem chosen (x : V) (d : D) :
    (P.tree (.inr i)).pick (.inl x) = .inl d ↔
    x ≠ A.vertex (g i) ∧ pick P i x = d := by
  constructor
  · intro eq
    refine ⟨?_,by rw [pick,eq]; rfl⟩
    rintro rfl
    rw [start] at eq
    contradiction
  rintro ⟨ne,rfl⟩
  obtain ⟨a,e⟩ := old P i x ne
  rw [pick,e]
  rfl

theorem at_parent (x : V) (ne : x ≠ A.vertex (g i)) :
    (P.tree (.inr i)).parent (.inl x) = .inl (A.End (pick P i x)) := by
  have eq := (chosen P i x _).mpr ⟨ne,rfl⟩
  rw [Layout.Tree.parent,eq]
  rfl

theorem rise (x : V) : (P.tree (.inr i)).depth (.inl x) =
    (P.tree (.inr i)).depth ((P.tree (.inr i)).parent (.inl x)) + 1 :=
  (P.tree (.inr i)).rise _ (P.nonroot.mpr (by simp))

def restricted (ok : A.Valid face) : A.Tree where
  dual := ok.dual
  root := A.vertex (g i)
  pick := pick P i
  origin x := by
    by_cases e : x = A.vertex (g i)
    · rw [e,pick,start]; rfl
    have h := (P.tree (.inr i)).origin (.inl x)
    rw [(chosen P i x _).mpr ⟨e,rfl⟩] at h
    exact Sum.inl.inj h
  depth x := (P.tree (.inr i)).depth (.inl x) - 1
  zero := by
    have h := rise P i (A.vertex (g i))
    rw [Layout.Tree.parent,start] at h
    change _ = (P.tree (.inr i)).depth (.inr i)+1 at h
    have z := (P.tree (.inr i)).zero
    rw [P.root] at z
    omega
  rise x ne := by
    have a := rise P i x
    rw [at_parent P i x ne] at a
    have b := rise P i (A.End (pick P i x))
    omega

def dist (x : V) := P.dist (.inr i) (.inl x) - 1

theorem compatible (ok : A.Valid face) :
    RootMetric (restricted P i ok) w (dist P i) := by
  constructor
  · have t := P.cost (.inr i) (.inl (A.vertex (g i))) (by simp)
    rw [Layout.Tree.parent,start] at t
    change _ = P.dist (.inr i) (.inr i) + 1 at t
    rw [P.real.self] at t
    change P.dist (.inr i) (.inl (A.vertex (g i))) - 1 = 0
    omega
  · intro x ne
    have t := P.cost (.inr i) (.inl x) (by simp)
    rw [at_parent P i x ne,(chosen P i x _).mpr ⟨ne,rfl⟩] at t
    change _ = P.dist (.inr i) (.inl (A.End (pick P i x))) + w (pick P i x) at t
    change P.dist (.inr i) (.inl x) - 1 =
      P.dist (.inr i) (.inl (A.End (pick P i x))) - 1 + w (pick P i x)
    omega
  intro d
  have t := P.last (.inr i) (.inl d)
  change P.dist (.inr i) (.inl (A.vertex d)) ≤
    P.dist (.inr i) (.inl (A.End d)) + w d at t
  unfold dist
  omega

end Diameter.Attach
