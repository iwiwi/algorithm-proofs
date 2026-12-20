module

public import DynamicLIS.RamFootprint

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.RAM
open Machine Dual

variable {K : Type} {x y z : Value K} {a c : Code}
  {i j k m n W t u b lo hi : Nat} {ed : Edit K} {ws xs ys : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {B B' : Buffer K}

variable {R S T : Bank K} {D E : Storage K}

variable [LT K] [DecidableLT K] {cpu : CPU K}

variable {s s' : Stage K} {mode : Frame K}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

structure Represents (lo n b : Nat) (D : Storage K) (ws : List K) : Prop where
  length : ws.length≤n
  real : Real b ws D.view
  valid : Valid lo n b (answer D)

theorem Represents.exact (hr : Represents lo n b D ws) : Exact ws D.report := hr.real.correct

theorem Represents.peak (hr : Represents lo n b D ws) : (answer D).footprint≤peakWords n :=
  hr.valid.peak

/-- A query needs one array read at a valid address and one projection. -/
theorem Represents.read (hr : Represents lo n b D ws) :
    ∃ i w,D.live.root=.ptr i ∧ i<D.live.mem.used ∧ i<D.live.mem.cells.size ∧
      D.live.mem.cells[i]?=some (.num D.report,w) ∧ D.report≤limit b := by
  obtain ⟨age,X,Y,h,hl,_,_⟩ := hr.real
  obtain ⟨_,_,v,rfl⟩ := h.bound
  obtain ⟨i,r,w,hi,hs,he,ha,_⟩ := hl.data.fields
  change i<D.live.mem.used at hs
  have hc := Nat.lt_of_lt_of_le hs D.live.mem.cut
  change D.live.mem.cells[i]?.getD nullCell=(r,w) at he
  rw [Array.getElem?_eq_getElem hc,Option.getD_some,ha.nat_eq] at he
  have hv : D.report=(tails ws).length := hl.report
  refine ⟨i,w,hi,hs,hc,?_,?_⟩
  · rw [Array.getElem?_eq_getElem hc,he,hv]
  rw [hv]
  exact hl.split.1.nat.2

theorem from_blank (hn : Scale n b) (hw : ws.length≤n) (hl : lo≤m) (hu : m≤arena n) :
    ∃ D t,t≤initialTicks n ∧ Run lo n b (start n m ws) t D ∧ Represents lo n b D ws := by
  obtain ⟨F,t,ht,hs,hr⟩ := hn.preprocess hw
  obtain ⟨D,hj,hd⟩ := refine_session (s:=start n m ws) hs (start_room hl hu)
  rw [←hd] at hr
  exact ⟨D,t,ht,hj,hw,hr,hj.end_valid⟩

theorem Represents.edit (hr : Represents lo n b D ws) (hn : Scale n b) (he : ed.legal n ws) :
    ∃ E t,t≤editTicks n b ∧ Run lo n b (.beginEdit D ed) t E ∧
      Represents lo n b E (ed.apply ws) := by
  obtain ⟨F,t,ht,hs,hf⟩ := hn.step hr.real he
  obtain ⟨E,hj,hd⟩ := refine_session (s:=.beginEdit D ed) hs hr.valid.reserved
  rw [←hd] at hf
  exact ⟨E,t,ht,hj,Edit.length_le he,hf,hj.end_valid⟩

end DynamicLIS.Square.RAM
