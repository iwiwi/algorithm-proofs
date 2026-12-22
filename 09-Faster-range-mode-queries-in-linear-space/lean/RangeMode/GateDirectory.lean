module

public import RangeMode.GateRun

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

namespace Plan

def other (p : Plan) (i j : Nat) := if p.side then p.b.anchor i else p.b.anchor j
def lhs (p : Plan) (x y : Nat) := if p.side then y else p.b.anchor x
def rhs (p : Plan) (x y : Nat) := if p.side then p.b.anchor x else y

theorem other_lt {p : Plan} {i j : Nat} (hi : i < p.b.Q) (hj : j < p.b.Q) :
    p.other i j < p.b.p.G := by
  unfold other; split
  · exact Frame.anchor_lt hi
  · exact Frame.anchor_lt hj

theorem lhs_eq (p : Plan) (i j : Nat) :
    p.lhs (p.slot i j) (p.other i j) = p.b.anchor i := by
  cases h : p.side <;> simp [lhs,slot,other,h]

theorem rhs_eq (p : Plan) (i j : Nat) :
    p.rhs (p.slot i j) (p.other i j) = p.b.anchor j := by
  cases h : p.side <;> simp [rhs,slot,other,h]

def width (p : Plan) := 2+(p.b.p.t+1)
def entrySize (p : Plan) := p.b.Q*(p.b.p.G*(4*p.width))

def fields (p : Plan) (P : Prefixes) (g h z : Nat) : Mem :=
  let c := p.b.target P g h z
  let m := p.modPick P g h c
  append 2 (fun k => if k = 0 then c else m)
    (fun w => Family.seedFor p.b.p g h (p.b.quotient P) c m w)

def listings (p : Plan) (a : Menus) (P : Prefixes) : Mem :=
  pack (p.b.p.G*(4*p.width)) fun x =>
    pack (4*p.width) fun y =>
      pack p.width fun z =>
        p.fields ((a x).restrict P) (p.lhs x y) (p.rhs x y) z

def cells (p : Plan) (C : Nat) := p.entrySize + p.area C
def write (p : Plan) (C : Nat) (a : Menus) (P : Prefixes) (X : Book) :=
  append p.entrySize (p.listings a P) (p.index C a P X)
def get (p : Plan) (mem : Mem) (i j z : Nat) :=
  let u := view mem (p.slot i j*(p.b.p.G*(4*p.width)))
  view (view u (p.other i j*(4*p.width))) (z*p.width)

theorem get_ok {p : Plan} {C i j z : Nat} {X : Book} {a : Menus} {P : Prefixes} {mem : Mem}
    (hm : Agrees (p.cells C) mem (p.write C a P X))
    (hi : i < p.b.Q) (hj : j < p.b.Q) (hz : z < 4) :
    Agrees p.width (p.get mem i j z)
      (p.fields (p.localP a P i j) (p.b.anchor i) (p.b.anchor j) z) := by
  have h := pack_at (pack_at (pack_at (left_part hm) (slot_lt hi hj)) (other_lt hi hj)) hz
  rw [lhs_eq,rhs_eq] at h; exact h

def seeds (m : Mem) : Vec := fun w => (view m 2 w).toNat
def pick (p : Plan) (C : Nat) (code : Book) (a : Menus) (P : Prefixes) (mem : Mem)
    (i j z : Nat) : Work Nat :=
  let f := p.get mem i j z
  Work.charge 64 (p.run C (code (p.slot i j)) (seeds f) a P (view mem p.entrySize) i j
    (f 0).toNat (f 1).toNat)

structure Linked (p : Plan) (C : Nat) (a : Menus) (P : Prefixes) (X code : Book) : Prop where
  valid : p.Valid a
  covered : ∀ i < p.b.Q, Family.Covers p.b.p C (code i) (p.b.quotient ((a i).restrict P)) X
  small : ∀ g < p.b.p.G, Deep.Bounded (p.bulk C).D p.b.p.l (X g)
  row : ∀ i < p.b.Q, p.b.Monotone ((a i).restrict P)

theorem pick_spec {p : Plan} {C i j z : Nat} {code X : Book} {a : Menus} {P : Prefixes} {mem : Mem}
    (he : p.b.Enabled) (h : p.Linked C a P X code) (hij : i ≤ j) (hj : j < p.b.Q)
    (hm : Agrees (p.cells C) mem (p.write C a P X)) (hz : z < 4) :
    let y := p.localP a P i j
    let v := p.pick C code a P mem i j z
    v.time ≤ 64+p.runTime ∧ v.val < p.b.p.D ∧
      ∀ k < p.b.p.D, p.b.good y i j k →
      p.b.coarsePair y i j k = p.b.target y (p.b.anchor i) (p.b.anchor j) z →
      score y i j k ≤ score y i j v.val := by
  intro y
  have hi := Nat.lt_of_le_of_lt hij hj
  have hs := slot_lt hi hj
  have hy : p.b.Monotone y := h.row _ hs
  let f := p.get mem i j z
  let c := p.b.target y (p.b.anchor i) (p.b.anchor j) z
  let m := p.modPick y (p.b.anchor i) (p.b.anchor j) c
  have ha := get_ok hm hi hj hz
  dsimp only [fields,width] at ha
  have ht : c < 2^p.b.p.l :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Frame.center_lt hy he.pos _ _)
  have h0 : (f 0).toNat = c := (congrArg Int.toNat (left_part ha 0 (by decide))).trans (Int.toNat_natCast _)
  have h1 : (f 1).toNat = m := (congrArg Int.toNat (left_part ha 1 (by decide))).trans (Int.toNat_natCast _)
  have hseeds : Family.Seeds p.b.p (p.b.anchor i) (p.b.anchor j) (p.b.quotient y) c m (seeds f) := by
    intro w hw
    exact (congrArg Int.toNat (right_part ha w (by omega))).trans (Int.toNat_natCast _)
  obtain ⟨hb,hk,hu⟩ := run_spec he hy h.valid hij hj ht (show m = _ from rfl)
    (h.covered _ hs) h.small hseeds (right_part hm)
  dsimp only [pick,Work.charge]
  unfold f at h0 h1
  rw [h0,h1]
  refine ⟨Nat.add_le_add_left hb _,hk,?_⟩
  intro k h' hv ha'
  apply hu k h' hv
  have hx := Frame.coarse_good hy h' hij hv
  rw [ha'] at hx
  exact hx

end Plan

end RangeMode.Gate
