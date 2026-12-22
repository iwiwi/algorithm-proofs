module
public import Reach.SetAddress

@[expose] public section

/-! Work is charged in indexed probes, source visits, list-item
scans and graph traversal units. The binary searches are charged
their full fuel even on empty ranges. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush Assembly
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat} {R : List Record} {L : Pieces}

def levels (c : Frame Nat) := (total c).log2+1

def dyadCost (d : Nat) (p : Bands.Chunk) :=
  1+2*Dyadic.visits p.1 p.2.1 d 0

theorem dyad_cost (d : Nat) (p : Bands.Chunk) : dyadCost d p ≤ 3+8*d := by
  have := Dyadic.logarithmic p.1 p.2.1 d 0
  unfold dyadCost; omega

def bandCost (c : Frame Nat) (L : Pieces) (a : Nat) (d : Publish.Layout Nat)
    (x : Nat) (i : Fin L.length) (b : Linear.Band) :=
  let h := Contours.depth (L.get i)
  let P := parts (blocks c L a) d x i b.1 b.2
  6+2*(h+1)+(P.map (dyadCost h)).sum

theorem band_cost (c L a d x i b) : bandCost c L a d x i b ≤
    17+26*Contours.depth (L.get i) := by
  obtain ⟨l,r⟩ := b
  let h := Contours.depth (L.get i)
  have z : ∀ W : List Bands.Chunk, (W.map (dyadCost h)).sum ≤ W.length*(3+8*h) := by
    intro W; induction W with
    | nil => simp
    | cons v t ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := dyad_cost h v
      omega
  let P := parts (blocks c L a) d x i l r
  have val : P.length = 3 := rfl
  have u := z P
  change 6+2*(h+1)+(P.map (dyadCost h)).sum ≤ 17+26*h
  rw [val] at u
  omega

def attempt (c : Frame Nat) (L : Pieces) (a : Nat) (d : Publish.Layout Nat)
    (x : Nat) (i : Fin L.length) :=
  let h := Contours.depth (L.get i)
  6+5*h+((L.get i).bands x |>.map (bandCost c L a d x i)).sum

theorem atMostTwo (z : Record) (m : z ∈ instructions c l) (x : Nat) :
    (z.data.bands x).length ≤ 2 := by
  have inner (u : Bool) (m : z ∈ side c l u) : (z.data.bands x).length ≤ 2 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    dsimp only [catalog,diagonalRow]
    split
    · rw [Linear.size]; split <;> decide
    exact Nat.zero_le _
  have out (u : Bool) : ((over c l u).data.bands x).length ≤ 2 := by
    dsimp only [over,cross]
    split <;> simp
  have f := (List.mem_filter.mp m).1
  simp only [raw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with (t|t)|rfl|rfl
  · exact inner _ t
  · exact inner _ t
  · exact out _
  exact out _

end Reach.Code
