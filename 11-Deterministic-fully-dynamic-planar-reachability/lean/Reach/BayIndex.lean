module
public import Reach.BayExecute

@[expose] public section

/-! Bidirectional index for the contour lists, including the exact absent-key convention. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

abbrev LineIndex := Nat × Tree Nat × Tree Nat
abbrev Index := LineIndex × LineIndex

def lineIndex (v : List Nat) : LineIndex := (v.length,vector v,table v.zipIdx)
def index (p : Pair) := (lineIndex p.1,lineIndex p.2)
def seatsOf (S : Sheet) := index (borders S)

theorem idx_miss {n : Nat} {w : List Nat} (m : n ∉ w) : w.idxOf n = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.mem_cons,not_or] at m
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm m.1),ih m.2]

theorem index_ok {w : List Nat} (h : w.Nodup) (n : Nat) :
    ((table w.zipIdx).get n).getD w.length = w.idxOf n := by
  by_cases e : n ∈ w
  · obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp e
    have k : (table w.zipIdx).get n = some i := by
      apply table_unique
      intro j
      rw [List.mk_mem_zipIdx_iff_getElem?]
      exact ⟨fun t => (ordinal h u).symm.trans (ordinal h t),fun t => t ▸ u⟩
    rw [k,Option.getD_some,ordinal h u]
  have k : (table w.zipIdx).get n = none :=
    table_spec (fun _ => ⟨fun t => (e (Sweeps.zip_sub t)).elim,by simp⟩)
  rw [k,Option.getD_none,idx_miss e]

theorem make_lineIndex (q : Quick Γ v) (s : bounded Γ.size (fun i => (v i).length)) :
    Makes Γ (fun i => lineIndex (v i)) (fun i => (v i).length) := by
  apply (q.length s).pair
  apply (q.vector s).pair
  apply (q.zipIdx s).join
  intro J Δ π p k
  exact k.table.relax (by intro; simp)

theorem read_rank (q : Quick Γ (fun i => lineIndex (v i))) (h : ∀ i, (v i).Nodup) (u : Quick Γ x) :
    Quick Γ (fun i => (v i).idxOf (x i)) :=
  (q.second.second.lookup u q.first).congr (fun i => index_ok (h i) _)

theorem read_indexed (q : Quick Γ (fun i => lineIndex (v i))) :
    Access Γ (fun i j => (v i).getD j 0) := by
  intro J Δ π x p u
  exact (read_point (p.get q.second.first) u).congr (by
    intro; simp [Same.point,List.getD_eq_getElem?_getD])

theorem read_side (q : Quick Γ (fun i => index (P i)))
    (h : ∀ i, (P i).1.Nodup) (u : Quick Γ x) :
    Quick Γ (fun i => sideOf (take (P i)) (x i)) := by
  apply ((read_rank q.first h u).lt q.first.first).neg.congr
  intro i
  simp [sideOf,take,index,lineIndex,List.idxOf_lt_length_iff]

end Reach.Bay
