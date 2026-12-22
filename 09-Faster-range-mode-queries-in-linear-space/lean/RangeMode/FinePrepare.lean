module

public import RangeMode.FinePower

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def headerCmd := write (K 5*R 0) (R 6)
def prepareCmd (f : Nat) := setup ;;ₘ positionProgram ;;ₘ bits 4 3 0 ;;ₘ
    gridCmd f ;;ₘ headerCmd ;;ₘ allRows ;;ₘ set 0 (K 12*R 0)

variable {A : List Nat} {B Q f n L : Nat}

theorem prep_cost (h : Clock n B Q L f) (hg : 2^(Linear.grid L)≤Q) :
    20*L+(1014*(n*2^(Linear.grid L))+(3+3*L+(19+9*L+
      (1+((2+Q*(8+8*n))+1))))) ≤ 1200*(n*Q) := by
  have he := Nat.mul_le_mul_left n hg
  have hp := h.pos
  have hq := Nat.pos_of_mul_pos_right (Nat.lt_trans hp h.low)
  have := Nat.le_mul_of_pos_right n hq
  have := Nat.le_mul_of_pos_left Q hp
  have := h.len
  rw [Nat.mul_add Q,Nat.mul_left_comm Q 8,Nat.mul_comm Q n]; omega

theorem construct (h : Clock A.length B Q (A.length.log2+1) f)
    (hg : 2^(Linear.grid (A.length.log2+1))≤Q)
    (keys : ∀ x ∈ A, x < 2^width A.length) :
    ∃ u v, u 0=12*A.length ∧ Book A B Q v ∧
      Exec (cap A.length) (prepareCmd f) (input [A.length]) (Positions.key A)
        u v (1200*(A.length*Q)) := by
  have hn := h.pos
  have sc := Linear.choose_scale hn
  obtain ⟨a,_,ha,ea⟩ := setup_spec (m:=Positions.key A) (r:=input [A.length]) sc rfl rfl rfl
  obtain ⟨b,m,kb,hm,eb⟩ := built_positions sc ha keys (m:=Positions.key A) (fun _ _ => rfl)
  have h0 := (kb.eq 0).trans ha.1
  obtain ⟨d,kd,h4,h3,ed⟩ := bits_spec (m:=m) (j:=4) (k:=3) (z:=0) hn hn
    (by omega) (by decide) (by decide) (by decide) h0
  obtain ⟨u,ku,h6,h7,eu⟩ := clock_spec (m:=m) h h3 h4
  have h₀ := (ku.eq 0).trans ((kd.eq 0).trans h0)
  let w := put m (5*A.length) B
  have kw : Keep (5*A.length) m w := (Keep.self _ _).edit _ _ (Nat.le_refl _)
  have ew : Exec (cap A.length) headerCmd u m u w 1 := by
    apply store; unfold cap; msimp <;> omega
  obtain ⟨x,v,kx,hv,ex⟩ := buildAll h.toShape (pos_keep hm kw (Nat.le_refl _))
    (by simp [w,put]) h₀ h6 h7
  have hx := (kx.eq 0).trans h₀
  refine ⟨put x 0 (12*A.length),v,by simp [put],hv,
    (ea.seq (eb.seq (ed.seq (eu.seq (ew.seq (ex.seq (assign ?_))))))).le (prep_cost h hg)⟩
  unfold cap; msimp <;> omega

def prepRate (f : Nat) := 1200*(prepareCmd f).cost+1
def askRate := 348*queryCmd.cost+1

theorem prepare (h : Clock A.length B Q (A.length.log2+1) f)
    (hg : 2^(Linear.grid (A.length.log2+1))≤Q)
    (keys : ∀ x ∈ A, x < 2^width A.length) :
    ∃ t pre, Finishes (prepareCmd f).program (width A.length) (startPre A) t pre ∧
      Within (cap A.length) (prepareCmd f).program (width A.length) (startPre A) t ∧
      t≤prepRate f*(A.length*Q) ∧ pre.reg 0=12*A.length ∧
      Book A B Q (retained pre (pre.reg 0)) ∧ Valid (width A.length) pre := by
  have hb := cap_fits h.pos
  have hx : ∀ x ∈ [A.length], x < 2^width A.length := by
    intro x he; simp at he; unfold cap at hb; omega
  obtain ⟨u,v,hu,hv,eu⟩ := construct h hg keys
  obtain ⟨t,a,fa,wa,ta,ra,ma,va⟩ :=
    eu.program (Nat.le_of_lt hb) (by simp) hx (raw_small keys)
  have hr := ra.trans hu
  have hk : Keep (12*A.length) v (retained a (a.reg 0)) := by
    intro i hi; simp [retained,hr,hi,ma]
  refine ⟨t,a,fa,wa,?_,hr,retain h.toShape hv hk,va⟩
  have hp := Nat.mul_pos h.pos (Nat.pos_of_mul_pos_right (Nat.lt_trans h.pos h.low))
  rw [prepRate,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm]
  omega

end RangeMode.Fine
