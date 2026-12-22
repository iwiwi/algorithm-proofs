module
public import Reach.FixedTiles

@[expose] public section

/-! Assign each represented ordered pair to one leaf. A missing pair needs no path. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

variable {e : Key n} {i j : Address}

namespace Tile
variable {z : Tile n}

def path (z : Tile n) (e : Key n) : Nat → Address
  | 0 => []
  | d+1 =>
    let b := decide (e ∉ z.left)
    b :: (z.next b).path e d

theorem path_length (z : Tile n) (e : Key n) (d : Nat) : (z.path e d).length = d := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => simp [path,ih]

theorem next_subset (z : Tile n) (b : Bool) : (z.next b).body ⊆ z.body := by
  have k := z.halves
  cases b <;> simp only [next]
  · exact fun _ a => k ▸ List.mem_append_left z.right a
  exact fun _ a => k ▸ List.mem_append_right z.left a

theorem walk_subset (z : Tile n) (i : Address) : (z.walk i).body ⊆ z.body := by
  induction i generalizing z with
  | nil => exact fun _ t => t
  | cons b i ih => exact fun _ t => next_subset z b (ih _ t)

theorem path_prefix (s : z.allKeys.Nodup) {d} (l : i.length ≤ d) (k : e ∈ (z.walk i).body) :
    i <+: z.path e d := by
  induction d generalizing z i with
  | zero =>
    have t := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
    subst i; exact ⟨[],rfl⟩
  | succ d ih =>
    cases i with
    | nil => exact List.nil_prefix
    | cons b i =>
      have j := walk_subset (z.next b) i k
      have h : b = decide (e ∉ z.left) := by
        cases b
        · simp only [next] at j; simp [j]
        · simp only [next] at j
          have u : e ∉ z.left := fun t => disjoint s _ t j
          simp [u]
      simp only [path,←h,List.cons_prefix_cons,true_and]
      exact ih (by rwa [next_all]) (by simpa using l) k

end Tile

def locate (L : List (Key n)) (e : Key n) :=
  if e ∈ L then (Tile.root L).path e (tall n) else []

theorem locate_size (L : List (Key n)) (e : Key n) :
    (locate L e).length ≤ tall n := by
  unfold locate; split
  · rw [Tile.path_length]; exact Nat.le_refl _
  simp

def affected (L : List (Key n)) (o : Op n) (i : Address) :=
  ∃ e ∈ route o, i <+: locate L e

def tile (L : List (Key n)) (i : Address) := (Tile.root L).walk i

theorem tile_all (L : List (Key n)) (i : Address) : (tile L i).allKeys = L :=
  (Tile.walk_all ..).trans (Tile.root_all _)

theorem tile_seq (s : sequence G L) (i : Address) : sequence G (tile L i).allKeys := by
  rwa [tile_all]

theorem needed_covered (s : sequence G L) (l : i.length ≤ tall n)
    (h : needed o (tile L i).body) : affected L o i := by
  obtain ⟨e,v,m⟩ := h
  have u : e ∈ L := Tile.walk_subset (Tile.root L) i m
  refine ⟨e,v,?_⟩
  rw [locate,ite_eq_left u]
  exact Tile.path_prefix (by rw [Tile.root_all]; exact s.1.1) l m

theorem affected_root (L : List (Key n)) (o : Op n) : affected L o [] :=
  ⟨(o.a,o.a),by simp [route],List.nil_prefix⟩

end Reach.Snapshot
