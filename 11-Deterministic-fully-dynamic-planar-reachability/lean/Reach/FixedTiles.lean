module
public import Reach.TicketWords

@[expose] public section

/-! Static binary subdivision into fixed intervals. An address is its bit string from the root. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

abbrev Address := List Bool

def tall (n : Nat) := (logScale n + 1) / 2 + 3

theorem tree_slots (n : Nat) : 2^tall n = 8*radius n := by
  rw [tall,Nat.pow_add,Nat.mul_comm]; rfl

theorem depth_log (n : Nat) : tall n ≤ logScale n + 3 := by
  unfold tall; omega

structure Tile (n : Nat) where
  prior : List (Key n)
  body : List (Key n)
  post : List (Key n)

namespace Tile
variable {z : Tile n} {b : Bool} {i j : Address}

def allKeys (z : Tile n) := z.prior ++ z.body ++ z.post

def root (L : List (Key n)) : Tile n := ⟨[],L,[]⟩

def half (z : Tile n) : Nat := z.body.length / 2

def left (z : Tile n) := z.body.take z.half
def right (z : Tile n) := z.body.drop z.half

def next (z : Tile n) : Bool → Tile n
  | false => ⟨z.prior,z.left,z.right++z.post⟩
  | true => ⟨z.prior++z.left,z.right,z.post⟩

def walk (z : Tile n) : Address → Tile n
  | [] => z
  | b::i => (z.next b).walk i

theorem root_all (L : List (Key n)) : (root L).allKeys = L := by simp [allKeys,root]

theorem halves (z : Tile n) : z.left ++ z.right = z.body := List.take_append_drop ..

theorem next_all (z : Tile n) (b : Bool) : (z.next b).allKeys = z.allKeys := by
  have e := z.halves
  cases b <;> simp only [next,allKeys] <;> simp only [List.append_assoc]
  all_goals rw [←List.append_assoc z.left z.right,e]

theorem walk_all (z : Tile n) (i : Address) : (z.walk i).allKeys = z.allKeys := by
  induction i generalizing z with
  | nil => rfl
  | cons b i ih => exact (ih _).trans (z.next_all b)

theorem walk_append (z : Tile n) (i j : Address) : z.walk (i++j) = (z.walk i).walk j := by
  induction i generalizing z with
  | nil => rfl
  | cons b i ih => exact ih (z.next b)

theorem descend (z : Tile n) (i : Address) (b : Bool) :
    z.walk (i++[b]) = (z.walk i).next b := z.walk_append i _

theorem next_width {w : Nat} (h : z.body.length ≤ 2*w) (b : Bool) :
    (z.next b).body.length ≤ w := by
  cases b <;> simp only [next,left,right,List.length_drop,List.length_take,half] <;> omega

theorem walk_width {w : Nat} (h : z.body.length ≤ 2^i.length*w) :
    (z.walk i).body.length ≤ w := by
  induction i generalizing z with
  | nil => simpa [walk] using h
  | cons b i ih =>
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc] at h
    exact ih (next_width h b)

theorem leaf_width (s : sequence G L) (a : planar G) (h : i.length = tall n) :
    ((root L).walk i).body.length ≤ radius n := by
  apply walk_width
  rw [h,tree_slots,Nat.mul_assoc,←Nat.pow_two]
  have l := Nat.mul_le_mul_left 8 (square n).1
  have t := s.length a
  change L.length ≤ _
  omega

theorem uniq (s : z.allKeys.Nodup) : z.body.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp s).1).2.1

theorem disjoint (s : z.allKeys.Nodup) (e : Key n) (a : e ∈ z.left) (b : e ∈ z.right) :
    False := by
  have t := uniq s
  rw [←z.halves] at t
  exact (List.nodup_append.mp t).2.2 _ a _ b rfl

end Tile

end Reach.Snapshot
