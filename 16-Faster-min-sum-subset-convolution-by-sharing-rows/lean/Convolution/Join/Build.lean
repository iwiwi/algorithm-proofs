module

public import Convolution.Join.Tilt

@[expose] public section
set_option autoImplicit false

/-! Charge the prefix scans and every record they generate. -/

namespace MSSC
variable {A I : Type} [Model A] {n k j : I → Nat} {x : I → A} {D z : I → Mask}

theorem ShortRows.allLeft (h : Small n D) :
    ShortRows n (fun i => MSSC.allLeft (D i)) :=
  Small.pair
    (Small.bools ((h.length.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (left_lengths p.2.property).1))
    (Small.bools ((h.length.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (left_lengths p.2.property).2))

def Known.allLeft (h : Known n x D) :
    Batch n x (fun i => MSSC.allLeft (D i))
      (fun i => 2^(D i).length + 3^(D i).length) := by
  let y i := cube (D i).length
  have hc := (h.length.fast.cube h.small.length).grow
    (b := fun i => 2^(D i).length + 3^(D i).length) (Within.by_le fun _ => Nat.le_add_right _ _)
  have hz := (ShortRows.cube h.small.length).arg x
  have hd := hz.diff (h.member y)
  have hr := (h.member y).diff hz
  have hu := (ShortRows.splits hd.small).arg (fun p : AtList y => (x p.1,p.2.val))
  have hl := hd.splits.map (f := fun p : AtList y => rowLeft (D p.1) p.2.val)
    (((hr.member _).cup hu.fst).pair (hz.member _)).fast
  apply hc.flat (f := fun i z => (MSSC.splits (MSSC.diff z (D i))).map (rowLeft (D i) z))
    (w := fun i z => 2^MSSC.pop (MSSC.diff z (D i))) hl
  exact Within.by_le fun i => by
    have he := left_count_le (D i)
    rw [MSSC.allLeft,length_bind] at he
    simp only [List.length_map,length_splits] at he
    exact Nat.le_trans he (Nat.le_add_left _ _)

def Known.shortlist (h : Known n x D) (hk : Known n x k) (hj : Known n x j) :
    Batch n x (fun i => MSSC.shortlist (D i) (k i) (j i))
      (fun i => 2^(D i).length + 3^(D i).length) :=
  h.allLeft.filter (f := fun i => keepLeft (k i) (j i))
    ((((ShortRows.allLeft h.small).arg x).snd.pop.eq ((hk.add hj).member _)).and
      (((ShortRows.allLeft h.small).arg x).fst.pop.eq (hk.member _)))

def Known.allRight (h : Known n x D) :
    Batch n x (fun i => MSSC.allRight (D i))
      (fun i => 2^(D i).length + rightMass (D i)) := by
  let y i := cube (D i).length
  have hc := (h.length.fast.cube h.small.length).grow
    (b := fun i => 2^(D i).length + rightMass (D i)) (Within.by_le fun _ => Nat.le_add_right _ _)
  have hb := (ShortRows.cube h.small.length).arg x
  have hd := (h.member y).diff hb
  have hu := (ShortRows.splits hd.small).arg (fun p : AtList y => (x p.1,p.2.val))
  have hl := hd.splits.map (f := fun p : AtList y => rowRight p.2.val)
    (hu.fst.pair (hb.member _)).fast
  apply hc.flat (f := fun i b => (MSSC.splits (MSSC.diff (D i) b)).map (rowRight b))
    (w := fun i b => 2^MSSC.pop (MSSC.diff (D i) b)) hl
  exact Within.by_le fun _ => by
    rw [← right_count,MSSC.allRight,length_bind]
    simp only [List.length_map,length_splits]; exact Nat.le_add_left _ _

theorem ShortRows.shortlist (h : Small n D) (k j : I → Nat) :
    ShortRows n (fun i => MSSC.shortlist (D i) (k i) (j i)) :=
  (ShortRows.allLeft h).filter (fun i => keepLeft (k i) (j i))

theorem ShortRows.allRight (h : Small n D) :
    ShortRows n (fun i => MSSC.allRight (D i)) :=
  Small.pair
    (Small.bools ((h.length.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (right_lengths p.2.property).1))
    (Small.bools ((h.length.reindex Sigma.fst).mono fun p =>
      Nat.le_of_eq (right_lengths p.2.property).2))

end MSSC
