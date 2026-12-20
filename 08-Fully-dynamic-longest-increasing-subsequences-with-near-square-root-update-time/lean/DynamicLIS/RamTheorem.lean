module

public import DynamicLIS.RamStop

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

variable {v v' v'' : Device K}

def Maintains (n b : Nat) (D : Storage K) (ws : List K) : Prop :=
  Represents (arena n) n b D ws

/-- Cold start and online request use a single fixed transition
for every alphabet, capacity and history. -/
structure Online (K : Type) [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [DecidableLE K] (C n b : Nat) : Prop where
  scale : Scale n b
  root : b*b≤4*(n+1)
  numeric : limit b≤arena n
  addresses : arena n≤peakWords n ∧ program.length≤peakWords n
  allocation : peakWords n≤nearLinear C n
  bits : nearLinear C n<2^(logFactor C+3*logFactor n)
  preprocess : ∀ ws : List K,ws.length≤n →
    ∃ D,Finishes n b (cold n ws) (nearLinear C n) D ∧ Maintains n b D ws ∧ Exact ws D.report
  report : ∀ (D : Storage K) ws,Maintains n b D ws →
    ws.length≤n ∧ Exact ws D.report ∧ (answer D).footprint≤peakWords n ∧
    ∃ i w,D.live.root=.ptr i ∧ i<D.live.mem.used ∧ i<D.live.mem.cells.size ∧
      D.live.mem.cells[i]?=some (.num D.report,w) ∧ D.report≤limit b
  update : ∀ (D : Storage K) ws,Maintains n b D ws → ∀ ed : Edit K,ed.legal n ws →
    ∃ E,Finishes n b (request D ed) (squareRoot C n b) E ∧
      Maintains n b E (ed.apply ws) ∧ Exact (ed.apply ws) E.report

theorem online (hs : Scale n b) : Online K (500000000000+romCost program) n b := by
  refine ⟨hs,hs.upper,hs.limit_bound,(extent n).2,peak_le n,width _ _,?_,?_,?_⟩
  · intro ws hw
    obtain ⟨D,t,ht,hr,hf⟩ := from_blank hs hw (Nat.le_refl _) (Nat.le_refl _)
    have hj := (startup_trail hw).comp hr.trail
    have hle := Nat.le_trans (Nat.add_le_add_left ht (startup n)) (pre_ticks n)
    exact ⟨D,hj.within hle hf.valid,hf,hf.exact⟩
  · intro D ws h
    unfold Maintains at h
    exact ⟨h.length,h.exact,h.peak,h.read⟩
  intro D ws h ed he
  unfold Maintains at h
  obtain ⟨E,t,ht,hr,hf⟩ := h.edit hs he
  exact ⟨E,hr.trail.within (Nat.le_trans ht (edit_ticks n b)) hf.valid,hf,hf.exact⟩

/-- Exact fully dynamic strict LIS on a comparison machine.
All bounds are worst-case and cover the answer. -/
theorem dynamic_lis :
    ∃ C : Nat,∀ n : Nat,∃ b : Nat,∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K],Online K C n b := by
  refine ⟨500000000000+romCost program,?_⟩
  intro n
  obtain ⟨b,hb⟩ := choose_scale n
  exact ⟨b,fun _ _ _ _ _ _ _ => online hb⟩

end DynamicLIS.Square.RAM
