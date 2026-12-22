module
public import Reach.SingleBuild

@[expose] public section

/-! Single-face extraction from a possibly nonplanar emulator
presented as a list of signed triples. Here signs are ignored.
The charge includes initial enumeration of positions. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def tabulate (n : Nat) (pos : Nat → Nat) (l : List Arc) :=
  build n pos (depth n+1) l (List.range n) []

def spent (n : Nat) (pos : Nat → Nat) (l : List Arc) :=
  1+n+measure n pos (depth n+1) l (List.range n)

theorem table (h : Family (Real (present l) pos n)) :
    Represents n (present l) pos (List.range n) (tabulate n pos l) ∧
    spent n pos l ≤ 1+n+(8*n.log2+16)*(100*(l.length+n)) := by
  have e : Ordered n (List.range n) :=
    ⟨fun _ m => List.mem_range.mp m,List.pairwise_lt_range⟩
  obtain ⟨f,d,_⟩ := recursive h (k:=depth n+1)
    (l:=l) (fun _ _ _ _ => Iff.rfl) e (by rw [List.length_range]; omega)
  have t := scan_bound d
  rw [List.length_range] at t
  exact ⟨f,Nat.add_le_add_left t _⟩

theorem extract {V : Type} {G : Rel V} {orig : Nat → V}
    (face : Facial G orig n)
    (matchRows : ∀ i j, i < n → j < n →
      (Path G (orig i) (orig j) ↔ Path (present l) (pos i) (pos j))) :
    let t := tabulate n pos l
    spent n pos l ≤ 1+n+(8*n.log2+16)*(100*(l.length+n)) ∧
    (∀ b, b ∈ t → Ordered n b.cells) ∧ volume t ≤ 2*n ∧
    (∀ x, count t x ≤ 16*n.log2+33) ∧
    ∀ i j, covers n t i j ↔ i < n ∧ j < n ∧ Path G (orig i) (orig j) := by
  obtain ⟨r,w⟩ := table (true_family face matchRows)
  refine ⟨w,fun b m => (r.good _ m).ordered,by simpa using r.cells,?_,?_⟩
  · intro x
    have e := r.sparse x
    rw [List.length_range] at e
    exact Nat.le_trans e (rows_log n)
  intro i j
  rw [r.pairs,List.mem_range,List.mem_range]
  exact and_congr_right (fun a => and_congr_right (fun b => (matchRows i j a b).symm))

end Reach.Brush
