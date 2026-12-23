module

public import Diameter.WholeAnchor

@[expose] public section

/-!
# An anchor's own subblocks in relative coordinates

Use the first position in a subblock as its local name, eliminating
the need for a second inverse table.
-/

namespace Diameter.Cuts.Frame

open Window Names Minima

variable {b m n : Nat} {c : Cuts b m} {d : Cuts b n}
  (a : Frame c d) (i : Fin m)

def smallAt (z : Nat) := a.small.owner (c.col i z)

theorem ownsAt (z : Nat) : c.Has (d.lo (a.smallAt i z)) i ∧ c.Has (d.hi (a.smallAt i z)) i := by
  have h (x : Fin b) (e : d.Has x (a.smallAt i z)) : c.Has x i :=
    a.part _ _ _ _ (c.col_mem i z) (a.small.has _) e
  exact ⟨h _ (d.has_lo _),h _ (d.has_hi _)⟩

def intervalAt (z : Nat) : Segment :=
  let j := a.smallAt i z
  ⟨c.offset i (d.lo j),c.offset i (d.hi j),by
    have := d.last j
    have := d.range j
    unfold offset
    omega⟩

theorem fits (z : Nat) : (a.intervalAt i z).hi < c.len i :=
  c.offset_lt (a.ownsAt i z).2

theorem withinAt (z : Nat) : Within (c.segment i) (a.intervalAt i z) :=
  ⟨Nat.zero_le _,(indexIn.mpr (a.fits i z)).2⟩

theorem strictAt (z : Nat) {x : Nat} (mem : (a.intervalAt i z).In x) : x < c.len i :=
  Nat.lt_of_le_of_lt mem.2 (a.fits i z)

theorem relative_mem (z : Nat) {x : Nat} (le : x < c.len i) :
    (a.intervalAt i z).In x ↔ d.Has (c.col i x) (a.smallAt i z) := by
  have := (a.ownsAt i z).1.1
  have := (a.ownsAt i z).2.1
  have := d.last (a.smallAt i z)
  simp only [intervalAt,Segment.In,offset,Has,c.col_num i le]
  omega

theorem containsAt {z : Nat} (le : z < c.len i) : (a.intervalAt i z).In z :=
  (a.relative_mem i _ le).mpr (a.small.has _)

theorem part_eq {z x : Nat} (e : a.smallAt i z = a.smallAt i x) :
    a.intervalAt i z = a.intervalAt i x := by
  simp only [intervalAt,e]

theorem normal (z : Nat) : a.smallAt i (a.intervalAt i z).lo = a.smallAt i z := by
  apply a.small.owns.mpr
  let l := a.intervalAt i z
  exact (a.relative_mem i z (Nat.lt_of_le_of_lt l.order (a.fits i z))).mp
    ⟨Nat.le_refl _,l.order⟩

theorem separate (z x : Nat) : Disjoint (a.intervalAt i z) (a.intervalAt i x) := by
  rcases Nat.lt_trichotomy (a.smallAt i z).val (a.smallAt i x).val with h|e|h
  · have := d.gap _ _ h
    have := d.last (a.smallAt i z)
    have := (a.ownsAt i z).2.1
    right;left
    simp only [intervalAt,offset]
    omega
  · exact .inl (a.part_eq i (Fin.ext e))
  have := d.gap _ _ h
  have := d.last (a.smallAt i x)
  have := (a.ownsAt i x).2.1
  right;right
  simp only [intervalAt,offset]
  omega

theorem coordinates (z : Nat) {x : Nat} (e : (a.intervalAt i z).In x) :
    x-(a.intervalAt i z).lo < d.len (a.smallAt i z) ∧
    d.col (a.smallAt i z) (x-(a.intervalAt i z).lo) = c.col i x := by
  have h := a.strictAt i _ e
  have v := (a.relative_mem i z h).mp e
  have eq : x-(a.intervalAt i z).lo = d.offset (a.smallAt i z) (c.col i x) := by
    have := (a.ownsAt i z).1.1
    simp only [intervalAt,offset,c.col_num _ h]
    omega
  rw [eq]
  exact ⟨d.offset_lt v,d.col_at v⟩

variable {U : Type} (t : Sheets U n)

def recipe (z r : Nat) : Recipe :=
  let K := a.intervalAt i z
  ⟨K,fun j => (t (a.smallAt i z)).value r (j-K.lo)⟩

theorem weight {w : U → Fin b → Int} {P : Nat} (right : Full d w P t)
    (z : Nat) (u : U) {x : Nat} (e : (a.intervalAt i z).In x) :
    let tag := (t (a.smallAt i z)).code u
    w u (c.col i x) = (a.recipe i t z tag.tag).weight x + tag.initial := by
  obtain ⟨lt,eq⟩ := a.coordinates i z e
  have h := (right.ok (a.smallAt i z)).read u _ lt
  rw [row,eq,Int.add_comm] at h
  exact h

end Diameter.Cuts.Frame
