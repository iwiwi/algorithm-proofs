module

public import Convolution.Ultra.ShortRow

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Compute the selected checks, and, on success, all gaps and lists
for the next digit. Each of these programs takes time polynomial
in four to the dimension, with no dependence on the digit width. -/

namespace MSSC.Ultra

open Heavy Wide

def gaps (q : Digit) (r : Rows) := support (cube q.n) fun s => offsets q (r s)
def input (q : Digit) (r : Rows) := (q.n,r,q.entry 3)

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A}
    {s : I → Mask} {l : I → List Item} {a : I → Item} {c m : I → Int}
    {q : I → Digit} {r : I → Rows}

def tag (ha : Known n x a) (hc : Known n x c) (hm : Known n x m) :
    Batch n x (fun i => tagged (c i) (m i) (a i)) (fun _ => 1) := by
  have put (d : Int) : Fast n x (fun i => [(a i).mark d]) :=
    (ha.fast.fst.pair (ha.fast.snd.fst.pair (.lit _ d))).cons (.nil _ _)
  have t := hc.eq (hm.iadd (.int _ 1))
  refine ⟨((hc.eq hm).choose (put 0) (t.choose (put 1) (.nil _ _))).change ?_,.by_le ?_⟩
  · intro i; simp [tagged]
  · intro i; unfold tagged; repeat' split
    all_goals simp

def Strip.advanceCode (h : Strip n x q s l) :
    Batch n x (fun i => advance (q i) (l i)) (fun i => (l i).length) := by
  have g := tag (ShortRows.arg h.get.small.items x) h.prediction (h.minimum.member l)
  apply (Batch.fast h.get.fast).flat (w:=fun _ _ => 1)
    (f:=fun i a => tagged (guess (q i) ((l i).headD blank) a) (offsets (q i) (l i)) a) g
  simp only [mass_const,Nat.mul_one]
  exact .refl _ _

structure Ready {I : Type} (q : I → Digit) (r : I → Rows) : Prop where
  full : ∀ i, Full (q i).n (r i)
  count : ∀ i, volume (q i).n (r i) ≤ 3^(q i).n

namespace Ready

abbrev N (q : I → Digit) := fun i => Pivot.amount (q i).n
abbrev X (q : I → Digit) (r : I → Rows) := fun i => input (q i) (r i)

theorem size (h : Ready q r) : Poly (N q) (fun i => volume (q i).n (r i)) :=
  (Pivot.poly_all (dim q)).mono h.count

def header (_h : Ready q r) : Param (N q) (X q r) (dim q) :=
  ⟨(Fast.id _).fst,Pivot.poly_d _⟩

def strip (h : Ready q r) :
    Strip (fun z : Wide.Point (dim q) => N q z.1) (fun z => (X q r z.1,z.2.val))
      (fun z => q z.1) (fun z => z.2.val) (fun z => r z.1 z.2.val) := by
  have u := (ShortRows.cube h.header.poly).arg (X q r)
  have g := ((Fast.id (n:=N q) (X q r)).snd.member (masks q))
  have hv (z : Wide.Point (dim q)) := h.full z.1 _ z.2.property
  refine ⟨(g.fst.get u).see (Small.list ?_ ?_),g.snd,fun z => z.2.property,
    fun z => (hv z).1,fun z => (hv z).2⟩
  · exact (h.size.reindex Sigma.fst).mono fun z =>
      mass_mem_le z.2.property (fun a => (r z.1 a).length)
  · exact item_small (s:=fun z => z.1.2.val) _
      ((h.header.poly.reindex Sigma.fst).reindex Sigma.fst)
        (fun z => z.1.2.property) fun z => (hv z.1).2 _ z.2.property

def matrix (h : Ready q r) : Known (N q) (X q r) (fun i => rows (q i) (r i)) := by
  have a := h.strip.equations
  have hv : Poly (N q) (fun i => (rows (q i) (r i)).length) := by
    simp only [rows_length]; exact h.size
  have d := h.header
  have e := d.fast.cube d.poly
  have t := Pivot.poly_cube (dim q)
  let f i s := line (q i) (r i s)
  exact ⟨(e.code.fast t).work _ |>.concatFast (f:=f) (e.count.trans (t.within _)) (hv.within _)
      a.fast, Small.list hv (ShortRows.flat (xs:=masks q) (f:=f) a.small.items)⟩

def selection (h : Ready q r) :
    Fast (N q) (X q r) (fun i => chosen (q i) (r i)) :=
  select h.header (Pivot.poly_cube _) h.matrix fun _ => short_rows (h.full _)

def offsetsCode (h : Ready q r) :
    Fast (N q) (X q r) (fun i => gaps (q i) (r i)) := by
  apply Long.fill (k:=fun _ => 1) (v:=fun i s => offsets (q i) (r i s))
    h.header (fun _ => by decide) (((Pivot.poly_cube _).mul (.const 1)).within _)
  exact Long.short h.strip.minimum _

def forward (h : Ready q r) (ht : ∀ i, exactRows (q i) (r i)) :
    Fast (N q) (X q r) (fun i => (q i).next (r i)) := by
  let u i s := advance (q i) (r i s)
  have g := build (r:=u) (t:=fun i s => (r i s).length) h.header
    ((Pivot.poly_cube _).within (fun _ => 1)) (h.size.within _) h.strip.advanceCode
  apply g.change
  intro i; funext s
  by_cases hs : s ∈ cube (q i).n
  · exact (ite_eq_left hs).trans (updated (h.full i) (ht i) hs)
  · simp [Digit.next,restrict,hs]

end Ready
end MSSC.Ultra
