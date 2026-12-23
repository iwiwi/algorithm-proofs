module

public import Convolution.Join.Keys
public import Convolution.Share.ProductCost

@[expose] public section
set_option autoImplicit false

/-! Construction and expansion of the ticket lists. Right records have
only one copy per right suffix. There is no loop over suffix splits
outside the join. -/

namespace MSSC

def Probe.setup (j : Probe) (D : Mask) :=
  2*3^D.length + 2^j.d + (parts j.d j.k).length + size (j.sides D)

def Probe.debitBill (j : Probe) (D : Mask) :=
  j.setup D + j.matchesCost D

theorem Probe.size_eq (j : Probe) (D : Mask) :
    size (j.sides D) = (shortlist D j.i j.j).length * (chosen j.d j.k j.l).length +
      rightMass D * 2^j.d := by
  simp only [size,sides,length_cross,length_cube,right_count]

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Probe}
    {D : I → Mask} {l : I → Request} {r : I → Offer}

def Ready.request (h : Ready n x p) (hd : Known n x D) (hl : Known n x l) :
    Known n x (fun i => (p i).request (D i) (l i)) := by
  have hs := (hd.meet hl.fst.fst).pair ((hl.fst.snd.diff hl.fst.fst).diff hd)
  have hz := h.Z.read (hl.fst.snd.append (hl.snd.fst.cup hl.snd.snd))
  have hx := h.X.read (hl.fst.fst.append hl.snd.fst)
  have hm := h.modulus.res ((hz.isub h.e).isub hx) (fun _ => Probe.pos _)
  exact hs.pair (hl.snd.snd.pair ((Known.bit _ true).pair hm))

def Ready.offer (h : Ready n x p) (hd : Known n x D) (hr : Known n x r) :
    Known n x (fun i => (p i).offer (D i) (r i)) := by
  have hs := hr.fst.fst.pair (hr.fst.snd.diff hd)
  have hy := h.Y.read (hr.fst.snd.append hr.snd)
  exact hs.pair (hr.snd.pair (((h.j.known.broad hr.fst).bool).pair (h.modulus.res hy (fun _ => Probe.pos _))))

def Ready.sides (h : Ready n x p) (hd : Known n x D) :
    Work n x (fun i => (p i).sides (D i)) (fun i => (p i).setup (D i)) := by
  let b i := (p i).setup (D i)
  have nonneg (i : I) : 0 ≤ 2^(p i).d := Nat.zero_le _
  have hl := (hd.shortlist h.i.known h.j.known).grow (b := b) (Within.by_le fun i => by
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (D i).length
    have hp := nonneg i
    unfold b Probe.setup; omega)
  have hv := ((parts_work h.d h.k.known).filter
    (f := fun i u => decide (pop u.1 = (p i).l))
    (((ShortRows.parts h.d.poly _).arg x).fst.pop.eq (h.l.known.member _))).grow (b := b) (.by_le fun i => by
    have hp := nonneg i
    unfold b Probe.setup; omega)
  have hr := hd.allRight.grow (b := b) (.by_le fun i => by
    have := Nat.le_mul_of_pos_right (rightMass (D i)) (show 0 < 2^(p i).d from Nat.pow_pos (by decide))
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (D i).length
    have hp := nonneg i
    unfold b Probe.setup; rw [Probe.size_eq]; omega)
  have hu := (h.d.fast.cube h.d.poly).grow (b := b) (.by_le fun i => by
    have hp := nonneg i
    unfold b Probe.setup; omega)
  have h1 := hl.cross hv (.by_le fun i => by
    have hp := nonneg i
    unfold b Probe.setup; rw [Probe.size_eq]; unfold chosen; omega)
  have h2 := hr.cross hu (.by_le fun i => by
    have hp := nonneg i
    unfold b Probe.setup; rw [Probe.size_eq,right_count,length_cube]; omega)
  exact h1.code.both h2.code

theorem Ready.sideShort (h : Ready n x p) (hd : Known n x D) :
    ShortRows n (fun i => ((p i).sides (D i)).1) ∧
    ShortRows n (fun i => ((p i).sides (D i)).2) :=
  ⟨(ShortRows.shortlist hd.small _ _).cross ((ShortRows.parts h.d.poly _).filter _),
    (ShortRows.allRight hd.small).cross (.cube h.d.poly)⟩

def Ready.reports (h : Ready n x p) (hd : Known n x D) :
    Certified (Batch n x (fun i => (p i).reports (D i)) (fun i => (p i).debitBill (D i)))
      (ShortRows n (fun i => (p i).reports (D i))) := by
  let s i := (p i).sides (D i)
  let X i := (x i,s i)
  let l i := (s i).1
  let r i := (s i).2
  obtain ⟨sl,sr⟩ := h.sideShort hd
  have hl := ((h.attach s).member l).request ((hd.attach s).member l) (sl.arg X)
  have hr := ((h.attach s).member r).offer ((hd.attach s).member r) (sr.arg X)
  have hj := join_work (r := s) (a := fun i => (p i).request (D i))
    (b := fun i => (p i).offer (D i)) (Fast.id (n := n) X).snd hl hr
  refine ⟨?_,?_⟩
  · apply Batch.bind ((h.sides hd).keep.weaken fun _ => Nat.le_add_right _ _)
    apply hj.grow
    exact .by_le fun i => Nat.add_le_add (Nat.le_add_left _ _) (Probe.report_count ..)
  · simp only [Probe.reports,joined_eq]
    exact (sl.cross sr).filter _

end MSSC
