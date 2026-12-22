module

public import RangeMode.FinePatch

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Cross.Wide (factorW cutoffW)

def factor (c : Bulk.Core) := 24*dispatch.cost+316*finish.cost+14+Band.Params.factorT c
def rate (c : Bulk.Core) := (factor c)^2*Band.coeff c 1

/-- The middle call has exactly one concrete definition, with
integer cell semantics and a Work charge. The other two segments
execute ordinary RAM instructions. -/
def Served (s : Band.Board) (d : Data) (pre : State) (A : List Nat) (l z C : Nat) :=
  let n := A.length
  let L := n.log2+1
  let startState := startQuery pre n l z
  ∃ t v, Finishes dispatch.program (width n) startState t v ∧
    Within (cap n) dispatch.program (width n) startState t ∧
    v.mem=retained pre (pre.reg 0) ∧
    let response := answer s n d v
    let next := splice v response.val
    Valid (width n) next ∧
    ∃ k out, Finishes finish.program (width n) next k out ∧
      Within (cap n) finish.program (width n) next k ∧
      Exact A l z (out.reg 0) ∧ out.mem=v.mem ∧
      (t+response.time+k)^2*L^4≤C*n*(L.log2+1)

theorem served_rate {t n B L : Nat} {c : Bulk.Core}
    (ht : t ≤ factor c*B) (hp : B^2*L^4≤Band.coeff c 1*n*(L.log2+1)) :
    t^2*L^4 ≤ rate c*n*(L.log2+1) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2))
  rw [Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hp)
  simp only [rate,Nat.mul_assoc,Nat.le_refl]

theorem serve {c : Bulk.Core} {a : Band.Params} {A : List Nat}
    (h : Linked c A.length a) (keys : ∀ x ∈ A, x<2^width A.length) {pre : State}
    (hv : Valid (width A.length) pre) (hw : pre.reg 0=12*A.length)
    (hm : Book A a.B a.Q (retained pre (pre.reg 0))) {l z : Nat} (hl : l<z) (hz : z≤A.length) :
    Served a.board (data a.board A) pre A l z (rate c) := by
  let m := retained pre (pre.reg 0)
  let xs := [A.length,l,z,pre.reg 0]
  have hb := cap_fits h.clock.pos
  have hx : ∀ x ∈ xs, x < 2^width A.length := by
    intro x he; simp [xs] at he; unfold cap at hb; omega
  have hs : Small (width A.length) m := by
    intro i; unfold m retained; split
    · exact hv.2 _
    exact Nat.zero_lt_of_lt hb
  obtain ⟨r,hr,er⟩ := dispatch_spec (r:=input xs) h.clock.toShape hm hl hz rfl rfl rfl
  obtain ⟨t,v,ft,wt,ht,sv,vv⟩ := segment er (Nat.le_of_lt hb) rfl
    (Same.init xs m (by simp [xs])) (init_valid hx hs)
  let w := answer a.board A.length (data a.board A) v
  obtain ⟨ho,ha⟩ := answer_ok h hz hr sv
  have hh := safe h hl hz keys hr sv vv ho rfl
  obtain ⟨k,out,fk,wk,hk,he,hk'⟩ := resume a.bp hl hz hm hr ho sv hh
  refine ⟨t,v,ft,wt,sv.2,hh,k,out,fk,wk,he,hk'.trans sv.2.symm,?_⟩
  have hp := a.bp
  have h₁ := Nat.mul_le_mul_right dispatch.cost (by omega : 12+12*a.B≤24*a.B)
  have h₂ := Nat.mul_le_mul_right finish.cost (by omega : 20+296*a.B≤316*a.B)
  have ht' : t+w.time+k≤factor c*a.B := by
    change w.time≤_ at ha
    rw [Nat.mul_right_comm 24] at h₁
    rw [Nat.mul_right_comm 316] at h₂
    simp only [factor,Nat.add_mul]; omega
  exact served_rate ht' h.pace

theorem hybrid (c : Bulk.Core) (A : List Nat) (hn : 0<A.length)
    (hc : cutoffW c 1≤A.length.log2+1)
    (keys : ∀ x ∈ A, x<2^width A.length) :
    let n := A.length
    let a := (plan c (n.log2+1) hc).val
    let d := data a.board A
    ∃ t pre, Finishes (buildCmd c).program (width n) (startPre A) t pre ∧
      Within (cap n) (buildCmd c).program (width n) (startPre A) t ∧
      t*a.B≤2*prepRate (factorW c 1)*n^2 ∧ pre.reg 0=12*n ∧
      d.size+a.board.header+pre.reg 0+1≤5830*n ∧
      ∀ l z, l<z → z≤n → Served a.board d pre A l z (rate c) := by
  intro n a d
  have h : Linked c n a := link hn hc
  obtain ⟨t,pre,ht,hw,hp,hs,hm,hv⟩ := prepare h.clock h.rank keys
  refine ⟨t,pre,ht,hw,?_,hs,by rw [hs]; exact extent h,
    fun _ _ hl hz => serve h keys hv hs hm hl hz⟩
  apply Nat.le_trans (Nat.mul_le_mul_right a.B hp)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n h.clock.high))
  rw [Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)

end RangeMode.Fine
