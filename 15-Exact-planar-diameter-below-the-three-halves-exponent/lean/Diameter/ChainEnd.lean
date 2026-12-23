module

public import Diameter.MiddleLayer

@[expose] public section

/-!
# Passing the final partition to the top searches

The program obtains the final collection of patches from the last
list of groups. In particular this collection does not require a new
separator computation.
-/

namespace Diameter.Carve

open Planar.QCircuit Opening

variable {X Y F : Type} {G : Layout X Y} {face : Y → F}
  {n h f k z t N H L M r d P C A : Nat} {o : Origin G}
  {ht : X → Nat} {δ : o.Point → o.Point → Int} {g last : Layer G}
  {gs : List (Layer G)} {rs : List Nat} {root : Patch G} {xs : List (Patch G)}

def Last (root : Patch G) (last : Layer G) (z L M k d : Nat) :=
  ∃ r, Budget root r L d M k (parents last) ∧ Refines z L d (height k) last ∧
    Budget root z L (d+height k) M k (children last)

theorem Chain.finish (q : Chain root L M k r d xs (rs++[z]) (gs++[last])) :
    Last root last z L M k (d+rs.length*height k) := by
  induction gs generalizing xs r d rs with
  | nil =>
    cases rs with
    | nil =>
      cases q with
      | cons b _ a next =>
        simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
        exact ⟨_,b,a,next.head⟩
    | cons a rs => have := q.length;simp at this
  | cons g gs ih =>
    cases rs with
    | nil => have := q.length;simp at this
    | cons a rs =>
      cases q
      rename_i tail
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (rs.length*height k),←Nat.add_assoc]
      exact ih tail

theorem Chain.final (q : Chain root L M k r d xs (rs++[z]) (gs++[last])) :
    Family root (children last) := by
  simpa only [endpoint] using q.family

theorem Chain.remaining (q : Chain root L M k r d xs (rs++[z]) (gs++[last]))
    {u : Patch G} (p : u ∈ xs) {x : X} (m : u.marked x) : Mark (children last) x := by
  simpa only [endpoint] using q.descend ⟨_,p,m⟩

theorem Last.small (v : Last root last z L M k d) (wide : L*Layout.side z+1 ≤ t) :
    ∀ u ∈ children last, u.p.h ≤ z ∧ u.p.marks+1 ≤ t := by
  obtain ⟨_,_,_,b⟩ := v
  intro u m
  have z := (b.pieces u m).1
  exact ⟨z.1,Nat.le_trans (Nat.add_le_add_right z.2 _) wide⟩

theorem Last.number (v : Last root last z L M k d) :
    z*(children last).length ≤ (d+height k+1)*M := by
  obtain ⟨_,_,_,b⟩ := v
  exact b.length

theorem Chain.shaped (q : Chain root L M k r d xs (rs++[z]) gs) :
    ∃ front last, gs = front ++ [last] := by
  cases e : gs.reverse with
  | nil =>
    have l := congrArg List.length e
    rw [List.length_reverse,q.length,List.length_append] at l
    simp at l
  | cons l ys => exact ⟨ys.reverse,l,by simpa using congrArg List.reverse e⟩

end Diameter.Carve
