module

public import DynamicLIS.RamResponse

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

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

variable {h : Nat}

/-- Play the same adaptive policy on the numeric machine. -/
def Against (code : Layout) (C n b : Nat) : {w : List K} → {h : Nat} →
    Storage K → Policy K n w h → Prop
  | _,_,_,.stop => True
  | w,_,D,.send ed _ more =>
    Costed code n b (.beginEdit D ed) (squareRoot C n b) fun t E =>
      Exact (ed.apply w) E.report ∧ Against code C n b E (more t E)

theorem lower_policy (p : Policy K n ws h) (hgood : Follows C n b D p)
    (hd : D.packed (limit b)) :
    Against (link program) C n b D p := by
  induction p generalizing D with
  | stop => trivial
  | send ed legal more ih =>
    rw [Against]
    rw [Follows] at hgood
    exact (hgood.lower hd).map_packed (fun t E hg hv => ⟨hv.1,ih t E hv.2 hg⟩)

def Resident (n b : Nat) (D : Storage K) (ws : List K) :=
  Maintains n b D ws ∧ D.packed (limit b)

/-- Uniform comparison-machine target. All requests include the
new optimum in the returned state. The same code works for every
capacity, alphabet, initial sequence and adaptive horizon. -/
structure FullyDynamic (K : Type) [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K]
    [Std.LawfulOrderLT K] [DecidableLE K] (code : Layout) (C n b : Nat) : Prop where
  scale : Scale n b
  root : b*b≤4*(n+1)
  bounds : limit b≤arena n ∧ arena n≤peakWords n ∧ code.rom.size≤peakWords n ∧
    peakWords n≤nearLinear C n ∧ nearLinear C n<2^(logFactor C+3*logFactor n)
  preprocess : ∀ ws : List K,ws.length≤n →
    Costed code n b (.init n ws) (nearLinear C n) fun _ D =>
      Resident n b D ws ∧ Exact ws D.report
  read : ∀ (D : Storage K) ws,Resident n b D ws →
    ws.length≤n ∧ Exact ws D.report ∧ (Engine.returned D).words code≤peakWords n ∧
    ∃ i w,D.live.root=.ptr i ∧ i<D.live.mem.used ∧ i<D.live.mem.cells.size ∧
      D.live.mem.cells[i]?=some (.num D.report,w) ∧ D.report≤limit b
  edit : ∀ (D : Storage K) ws,Resident n b D ws → ∀ ed : Edit K,ed.legal n ws →
    Costed code n b (.beginEdit D ed) (squareRoot C n b) fun _ E =>
      Resident n b E (ed.apply ws) ∧ Exact (ed.apply ws) E.report
  histories : ∀ (ws : List K),ws.length≤n → ∀ (h : Nat) (p : Nat → Storage K → Policy K n ws h),
    Costed code n b (.init n ws) (nearLinear C n) fun t D =>
      Exact ws D.report ∧ Against code C n b D (p t D)

theorem Online.realize (ho : Online K C n b) : FullyDynamic K (link program) C n b := by
  have hlen : (link program).rom.size≤peakWords n :=
    Nat.le_trans (Nat.le_of_eq (assemble_size program)) ho.addresses.2
  refine ⟨ho.scale,ho.root,⟨ho.numeric,ho.addresses.1,hlen,ho.allocation,ho.bits⟩,?_,?_,?_,?_⟩
  · intro ws hw
    obtain ⟨D,hf,hm,hx⟩ := ho.preprocess ws hw
    have hc : Checked n b (nearLinear C n) (cold n ws) (fun _ E =>
        Maintains n b E ws ∧ Exact ws E.report) := hf.checked (fun _ _ => ⟨hm,hx⟩)
    exact (hc.lower trivial).map_packed (fun _ _ h₀ hv => ⟨⟨hv.1,h₀⟩,hv.2⟩)
  · intro D ws hm
    obtain ⟨hw,hx,hp,hr⟩ := ho.report D ws hm.1
    exact ⟨hw,hx,Nat.le_trans (Device.lower_peak (reply D)) hp,hr⟩
  · intro D ws hm ed he
    obtain ⟨E,hf,hn,hx⟩ := ho.update D ws hm.1 ed he
    have hc : Checked n b (squareRoot C n b) (request D ed) (fun _ F =>
        Maintains n b F (ed.apply ws) ∧ Exact (ed.apply ws) F.report) :=
      hf.checked (fun _ _ => ⟨hn,hx⟩)
    exact (hc.lower hm.2).map_packed (fun _ _ h₀ hv => ⟨⟨hv.1,h₀⟩,hv.2⟩)
  intro ws hw h p
  have hc := ho.adaptive ws hw h p
  exact (hc.lower trivial).map_packed (fun t D hd hv => ⟨hv.1,lower_policy (p t D) hv.2 hd⟩)

theorem compiled_dynamic_lis :
    ∃ (code : Layout) (C : Nat),code = link program ∧ code.valid ∧ ∀ n : Nat,∃ b : Nat,∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K],FullyDynamic K code C n b := by
  obtain ⟨C,hc⟩ := dynamic_lis
  refine ⟨link program,C,rfl,link_valid,?_⟩
  intro n
  obtain ⟨b,hb⟩ := hc n
  refine ⟨b,?_⟩
  intro K _ _ _ _ _ _
  exact (hb K).realize

theorem exact_dynamic_lis :
    ∃ (code : Layout) (C : Nat),code.valid ∧ ∀ n : Nat,∃ b : Nat,∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K],FullyDynamic K code C n b := by
  obtain ⟨code,C,_,hc,hr⟩ := compiled_dynamic_lis
  exact ⟨code,C,hc,hr⟩

end DynamicLIS.Square.RAM
