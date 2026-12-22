module
public import Planar.SReplant

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QFast QMinimum
open scoped Classical

namespace Sheet
variable {V : Type} (a : Page V) (w : V → Nat)

def fee : Score := shifted (score a) (fun i => w (a.vertex i)) (fun _ => 0)
theorem nat_fee (i j) :
    fee a w i j = ((price a i j + w (a.vertex i) : Nat) : Int) := by
  simp [fee,shifted,score]

theorem monge (h : a.Valid) : Monge (fee a w) (nr a) (nc a) := by
  apply Monge.shift
  cases a
  · intro i j k l _ h;exact False.elim (Nat.not_lt_zero j h)
  · exact h

def high := (nr a).log2+1
def plant (p : Nat → Bool) := Tree.plant (fee a w) (nc a) p (high a) 0 (nr a)
theorem sound (p : Nat → Bool) (h : a.Valid) :
    Tree.Planted (fee a w) (nc a) p 0 (nr a) (plant a w p) :=
  Tree.planted (monge a w h) (Nat.le_refl _) (Heap.deep _) _

theorem stable (p : Nat → Bool) (u : V → Nat)
    (h : ∀ i, i < nr a → p i = true → w (a.vertex i) = u (a.vertex i)) :
    plant a w p = plant a u p :=
  Replant.same_fees _ _ (by intro i _ b e k;rw [nat_fee,nat_fee,h _ b e])

theorem reset {p q : Nat → Bool} {i} (r : i < nr a)
    (e : ∀ k, k < nr a → k ≠ i → p k = q k) :
    Tree.change (fee a w) (nc a) i (q i) (high a) 0 (nr a) (plant a w p) = plant a w q :=
  Replant.single _ _ (Nat.zero_le _) r (Heap.deep _) (fun k _ u => e k u)

def offerAt (p : Nat → Bool) (C k : Nat) :=
  let j := k-nr a
  let f := (plant a w p).pick j
  if decide (nr a ≤ k) && f.isSome then (fee a w (f.getD 0) j).toNat else C

end Sheet

namespace Pane
variable (b : Pane)
abbrev V := b.p.V
abbrev page (i : Nat) := b.book.get i
abbrev nr (i : Nat) := Sheet.nr (b.page i)
abbrev nc (i : Nat) := Sheet.nc (b.page i)
abbrev point (i j : Nat) := (b.page i).vertex j

theorem page_rect {i} (r : i < b.book.count) :
    ∃ z ∈ b.plates, b.page i = Page.rect (z.tile b.origin (fun _ => b.cost)) := by
  rw [b.catalog_size] at r
  have h : i - ([] : List b.V).length < b.plates.length := r
  exact ⟨_,List.getElem_mem h,Rect.rect_at (Nat.zero_le _) h⟩

theorem actual {i} (r : i < b.book.count) : (b.page i).Valid := by
  obtain ⟨z,m,h⟩ := b.page_rect r
  rw [h];exact (b.marked.ok _ m).1.tile _

theorem orig {i} (r : i < b.book.count) : b.p.active b.origin := by
  rw [←b.head_eq (b.not_empty r)]
  exact (b.a.active _).mp (List.head_mem _)

theorem real {i} (r : i < b.book.count) (j : Nat) : b.p.active (b.point i j) := by
  obtain ⟨z,m,h⟩ := b.page_rect r
  obtain ⟨l,t⟩ := (b.marked.ok _ m).2
  simp only [point,h,Page.vertex,Rect.tile]
  split
  · rename_i u
    rw [List.getElem?_eq_getElem u]
    exact (b.edge_in m (List.getElem_mem u) (List.getElem_mem t)).1
  · by_cases u : j-z.row.length < z.col.length
    · rw [List.getElem?_eq_getElem u]
      exact (b.edge_in m (List.getElem_mem l) (List.getElem_mem u)).2
    rw [List.getElem?_eq_none (Nat.le_of_not_lt u)]
    exact b.orig r

variable (w : b.V → Nat) (p : b.V → Prop)
def paint (k : Key) := decide (p (b.book.atKey k))
def rowTree (q : Key → Bool) (i : Nat) := Sheet.plant (b.page i) w (fun j => q (i,j))
def trees (q : Key → Bool) := Trie.array b.book.count (fun i => Tree.store (b.rowTree w q i))
def grove := b.trees w (b.paint p)

theorem stable (u : b.V → Nat) (h : ∀ x, b.p.active x → p x → w x = u x) :
    b.grove w p = b.grove u p := by
  apply Trie.same
  intro i m
  have r := List.mem_range.mp (List.mem_reverse.mp m)
  exact congrArg Tree.store (Sheet.stable _ _ _ _ (fun j _ t =>
    h _ (b.real r j) (of_decide_eq_true t)))

theorem grove_same {q : b.V → Prop} (h : ∀ x, b.p.active x → (p x ↔ q x)) :
    b.grove w p = b.grove w q := by
  apply Trie.same
  intro i m
  have r := List.mem_range.mp (List.mem_reverse.mp m)
  apply congrArg Tree.store
  unfold rowTree Sheet.plant
  apply Replant.same_flags
  intro j _ _
  exact Bool.eq_iff_iff.mpr (by simp only [paint,decide_eq_true_eq];exact h _ (b.real r j))

def sample (C : Nat) (k : Key) :=
  Sheet.offerAt (b.page k.1) w (fun j => b.paint p (k.1,j)) C k.2
def cheapest (C : Nat) (v : b.V) := Minimum.fold C (b.sample w p C) (b.book.index v)

end Pane
end Planar.SCPU
