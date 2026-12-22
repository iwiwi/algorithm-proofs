module
public import Reach.Locator

@[expose] public section

/-! A persistent record per interval. Only leaves include raw ordered pairs. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

abbrev Record (n : Nat) := List (Key n) × PredV (Fin n) × Graph n

def node (L : List (Key n)) (H : List (Op n)) (i : Address) : Record n :=
  let z := tile L i
  ⟨if i.length=tall n then z.body else [],rimOf z.prior z.body z.post,
    summary H z.prior z.body z.post⟩

def goodRecord (a : Record n) := a.1.length ≤ radius n ∧
  size a.2.1 ≤ 2*width n ∧ expressible a.2.2

def nodeWords (n : Nat) := radius n * 3 + (2 * width n * 2 + sigWords n)

theorem record_words {b} (h : n+3 ≤ b) : Fits b (nodeWords n) (goodRecord (n:=n)) := by
  have keys := (key_words (n:=n) (b:=b) (by omega)).list (by omega) (radius n)
  have verts := (finiteWord (k:=n) (b:=b) (by omega)).predicate (by omega) (2*width n)
  exact (keys.pair (verts.pair (sig_words h))).sub (fun _ t => ⟨⟨t.1,fun _ _ => trivial⟩,t.2⟩)

theorem record_ok (s : sequence G L) (a : planar G) (h : H.length ≤ radius n) (i : Address) :
    goodRecord (node L H i) := by
  have k := tile_seq s i
  refine ⟨?_,rim_bound k,explain_at a k h⟩
  change (if i.length=tall n then (tile L i).body else []).length ≤ _
  split
  · exact Tile.leaf_width s a ‹_›
  exact Nat.zero_le _

variable {i : Address}

theorem node_fixed (s : sequence G L) (h : ¬affected L o i) (l : i.length ≤ tall n) :
    node L (o::H) i = node L H i := by
  have q := off_path (H:=H) (tile_seq s i) (fun t => h (needed_covered s l t))
  exact Prod.ext rfl (Prod.ext rfl q)

theorem node_body (h : i.length = tall n) : (node L H i).1 = (tile L i).body := by
  simp [node,h]

theorem node_ext (a : (node L H i).1 = (node K H i).1)
    (b : (node L H i).2.1 = (node K H i).2.1)
    (t : (node L F i).2.2 = (node K F i).2.2) : node L F i = node K F i :=
  Prod.ext a (Prod.ext b t)

theorem leaf_eq (h : i.length = tall n) (a : node L H i = node K H i)
    (F : List (Op n)) : node L F i = node K F i := by
  have u := congrArg Prod.fst a
  have t := congrArg (fun w => w.2.1) a
  rw [node_body h,node_body h] at u
  refine node_ext (congrArg Prod.fst a) t ?_
  change signature (remains (raw (tile L i).body) F) ((node L H i).2.1 ⋓ named F) =
    signature (remains (raw (tile K i).body) F) ((node K H i).2.1 ⋓ named F)
  rw [u,t]

theorem node_merge (L : List (Key n)) (H : List (Op n)) (i : Address) :
    (node L H i).2.2 = signature
      (add (node L H (i++[false])).2.2 (node L H (i++[true])).2.2)
      ((node L H i).2.1 ⋓ named H) := by
  simp only [node,tile,Tile.descend,Tile.next]
  let z := (Tile.root L).walk i
  have k := merge_intervals H z.prior z.left z.right z.post
  rw [Tile.halves] at k
  exact k

theorem inner_eq (a : node L H i = node K H i)
    (k : ∀ b, node L F (i++[b]) = node K F (i++[b])) : node L F i = node K F i := by
  have t : (node L F i).2.1 = (node K F i).2.1 := by exact (congrArg (fun w : Record n => w.2.1) a : (node L H i).2.1 = (node K H i).2.1)
  refine node_ext (H:=H) (congrArg Prod.fst a) (F:=F) (congrArg (fun w => w.2.1) a) ?_
  rw [node_merge L F i,node_merge K F i,k false,k true,t]

end Reach.Snapshot
