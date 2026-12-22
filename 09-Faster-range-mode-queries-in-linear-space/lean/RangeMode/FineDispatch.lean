module

public import RangeMode.FineProbe

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def aligned :=
  (set 10 (R 8*R 6) ;;ₘ set 11 (R 9*R 6) ;;ₘ set 7 base) ;;ₘ seek
def dispatch :=
  set 6 (W (K 5*R 0)) ;;ₘ splitGrid ;;ₘ cond (R 8) (R 9) aligned Concrete.empty

def firstCut (B l : Nat) := l/B+1
def finalCut (B z : Nat) := z/B
def left (B l z : Nat) := if firstCut B l≤finalCut B z then firstCut B l*B else l
def right (B l z : Nat) := if firstCut B l≤finalCut B z then finalCut B z*B else l
def inner (A : List Nat) (B l z : Nat) := peak A (left B l z) (right B l z)

structure Report (A : List Nat) (B l z : Nat) (r : Tape) : Prop where
  h0 : r 0=A.length
  h1 : r 1=l
  h2 : r 2=z
  h6 : r 6=B
  h10 : r 10=left B l z
  h11 : r 11=right B l z
  freq : r 13=min (2*B) (inner A B l z)
  fits : r 13≤Fringe.freq A (left B l z) (right B l z) (r 12)

variable {A : List Nat} {B Q l z : Nat} {r m : Tape}

theorem region (hb : 0<B) (hl : l<z) :
    l≤left B l z ∧ left B l z≤right B l z ∧ right B l z≤z ∧
    left B l z-l≤B ∧ z-right B l z≤B := by
  have hu := Nat.mod_lt l hb
  have hv := Nat.mod_lt z hb
  have hh := Nat.div_add_mod' l B
  have hx := Nat.div_add_mod' z B
  unfold left right firstCut finalCut
  by_cases hc : l/B+1 ≤ z/B <;> simp only [hc, ite_true, ite_false]
  · have h := hc
    have := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at this ⊢; omega
  · have h := hc
    have := Nat.mul_le_mul_right B (show z/B≤l/B by omega)
    omega

theorem dispatch_spec (h : Shape A.length B Q) (hm : Book A B Q m)
    (hl : l<z) (hz : z≤A.length)
    (h0 : r 0=A.length) (h1 : r 1=l) (h2 : r 2=z) :
    ∃ u, Report A B l z u ∧ Exec (cap A.length) dispatch r m u m (12+12*B) := by
  let i := firstCut B l
  let j := finalCut B z
  have hn := h.pos
  have hb := h.bp
  have hj : j<Q := (Nat.div_lt_iff_lt_mul hb).mpr (Nat.lt_of_le_of_lt hz h.low)
  have hv : j*B≤z := Nat.div_mul_le_self _ _
  let v := put (put (put r 6 B) 8 i) 9 j
  have h8 : v 8=i := by simp [v,put]
  have h9 : v 9=j := by simp [v,put]
  have h6 : v 6=B := by simp [v,put]
  have kv : Keep 6 r v := (((Keep.self _ _).edit 6 _).edit 8 _).edit 9 _
  have e0 := (kv.eq 0).trans h0
  have e1 := (kv.eq 1).trans h1
  have e2 := (kv.eq 2).trans h2
  have ee : Exec (cap A.length) (set 6 (W (K 5*R 0))) r m (put r 6 B) m 1 := by
    have := hm.header; apply assign; unfold cap; msimp <;> omega
  have ev : Exec (cap A.length) splitGrid (put r 6 B) m v m 2 := by
    have := Nat.div_le_self l B
    have := Nat.div_le_self z B
    refine .seq (assign (z:=i) ?_) (assign (z:=j) ?_)
    all_goals unfold cap; simp only [i,j,firstCut,finalCut]; msimp <;> omega
  by_cases hle : i≤j
  · have hi := Nat.lt_of_le_of_lt hle hj
    obtain ⟨_,hp,ht,_,_⟩ := shape_bound h hi
    rw [addr_step] at hp
    let p := addr A.length B i
    let a := put (put (put v 10 (i*B)) 11 (j*B)) 7 p
    have ka : Keep 7 v a := (((Keep.self _ _).edit 10 _).edit 11 _).edit 7 _
    have he : Exec (cap A.length)
        (set 10 (R 8*R 6) ;;ₘ set 11 (R 9*R 6) ;;ₘ set 7 base) v m a m 3 := by
      refine .seq (assign (z:=i*B) ?_) (.seq (assign (z:=j*B) ?_) (assign ?_))
      all_goals unfold cap; try simp only [base,p,addr]
      all_goals unfold addr at hp; msimp <;> omega
    obtain ⟨u,ku,hu,hw,eu⟩ := seek_spec (hm.rows i hi) hm.pos (by omega)
      (Nat.le_trans hv hz) hn ((ka.eq 6).trans h6) (by simp [a,p,put]) (by simp [a,put])
    have k := ka.chain ku
    have hyes : LEtest (cap A.length) v m (R 8) (R 9) :=
      ⟨trivial,trivial,by change v 8≤v 9; omega⟩
    have hh : left B l z=i*B := ite_eq_left hle
    have hg : right B l z=j*B := ite_eq_left hle
    refine ⟨u,⟨(k.eq 0).trans e0,(k.eq 1).trans e1,(k.eq 2).trans e2,(k.eq 6).trans h6,
      by rw [ku.eq 10,hh]; simp [a,put],by rw [ku.eq 11,hg]; simp [a,put],
      by rwa [inner,hh,hg],by rwa [hh,hg]⟩,
      (ee.seq (ev.seq (takeYes hyes (he.seq eu)))).le (by omega)⟩
  have hno : LTtest (cap A.length) v m (R 9) (R 8) :=
    ⟨trivial,trivial,by change v 9<v 8; omega⟩
  let a := put (put (put (put v 10 l) 11 l) 12 0) 13 0
  have he : Exec (cap A.length) Concrete.empty v m a m 4 := by
    refine .seq (assign (z:=l) ?_) (.seq (assign (z:=l) ?_)
      (.seq (assign (z:=0) ?_) (assign ?_)))
    all_goals unfold cap; msimp <;> omega
  have hh : left B l z=l := ite_eq_right hle
  have hg : right B l z=l := ite_eq_right hle
  refine ⟨a,⟨e0,e1,e2,h6,?_,?_,?_,?_⟩,(ee.seq (ev.seq (takeNo hno he))).le (by omega)⟩
  all_goals simp [a,put,inner,hh,hg,empty_peak A (Nat.le_refl _)]

end RangeMode.Fine
