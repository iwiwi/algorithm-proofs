module
public import Planar.SCopies

@[expose] public section

noncomputable section
namespace Planar.SCPU
open QCircuit Credit QPiece QFast
open scoped Classical

theorem indexed_sum {A : Type} (w : A → Nat) (s : A) (L : List A) :
    total (fun i => w (L[i]?.getD s)) (List.range L.length) = total w L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.length_cons,List.range_succ_eq_map,total,total,total_map]
    simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
    exact congrArg _ ih

theorem weighted_keys {V : Type} (s : V) (P : List (Page V)) (w : V → Nat) :
    total (fun k => w ((library s P).atKey k)) (library s P).keys =
      total (fun p => total (fun j => w (p.vertex j)) (List.range p.size)) P := by
  unfold Book.keys
  rw [total_flat]
  simp only [Book.slots,total_map]
  exact indexed_sum (fun p => total (fun j => w (p.vertex j)) (List.range p.size)) (.seed s none) P

namespace Rect
variable {V T : Type} (s : V) (d : T → V → V → Nat)
    (R : List (Rect T V)) (w : V → Nat)

theorem copies_eq (z : Rect T V) :
    total (fun j => w ((Page.rect (tile s d z)).vertex j))
      (List.range (Page.rect (tile s d z)).size) = copies w z := by
  simp only [Page.size,Page.vertex,tile,copies]
  rw [List.range_add,total_append,total_map]
  congr 1
  · refine Eq.trans (total_congr _ _ (fun i => w (z.row[i]?.getD s)) ?_) (indexed_sum ..)
    intro i h;simp [List.mem_range.mp h]
  · refine Eq.trans (total_congr _ _ (fun i => w (z.col[i]?.getD s)) ?_) (indexed_sum ..)
    intro i _
    simp [Nat.not_lt.mpr (Nat.le_add_right ..)]

theorem copies_book :
    total (fun k => w ((book s d R [] (fun _ => none)).atKey k))
      (book s d R [] (fun _ => none)).keys = total (copies w) R := by
  rw [book,assemble,weighted_keys]
  simp only [pages,List.map_nil,List.nil_append,total_map]
  exact total_congr _ _ _ (fun r _ => copies_eq s d w r)

theorem directory_length (v : V) :
    ((book s d R [] (fun _ => none)).index v).length =
      total (copies (fun x => if x = v then 1 else 0)) R := by
  rw [Book.index,Book.reg_eq,←copies_book s d,←total_filter, total_const,Nat.one_mul]
end Rect

namespace Pane
variable (b : Pane)

theorem darts_live : b.p.G.darts.list ≠ [] := by
  have := b.p.vertices
  have := b.p.faces
  have := b.p.G.euler
  intro h
  have z := b.p.G.darts.length
  rw [h,List.length_nil] at z
  omega

def origin := b.a.marks.headD (b.p.A.vertex (b.p.G.darts.list.head b.darts_live))
abbrev plates := b.tiling b.a.marks
abbrev book := Rect.book b.origin (fun _ => b.cost) b.plates [] (fun _ => none)
def positions := directory b.a.v b.book

theorem marked : Rect.Tiling (fun _ => b.cost) b.plates
    (fun _ x y => x ∈ b.a.marks ∧ y ∈ b.a.marks) :=
  b.tiled (fun x => (b.a.active x).mp)

theorem catalog_size : b.book.count = b.plates.length := Rect.count_eq .. |>.trans (Nat.zero_add _)
theorem key_count : b.book.volume = Rect.volume b.plates :=
  (Rect.volume_eq ..).trans (Nat.zero_add _)
theorem appearances (v : b.p.V) : (b.book.index v).length ≤ b.fanout :=
  Nat.le_trans (Nat.le_of_eq (Rect.directory_length ..)) (b.copies v)

end Pane

end Planar.SCPU
