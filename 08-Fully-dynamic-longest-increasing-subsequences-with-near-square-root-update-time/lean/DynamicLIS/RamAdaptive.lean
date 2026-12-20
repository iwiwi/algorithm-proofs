module

public import DynamicLIS.RamAccess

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

variable {C h : Nat}

/-- The next operation may use the full post-state and the observed
running time. The continuation may retain arbitrary earlier history.
The environment can stop early, including at capacity zero. -/
inductive Policy (K : Type) (n : Nat) : List K → Nat → Type where
  | stop {w : List K} {h : Nat} : Policy K n w h
  | send {w : List K} {h : Nat} (ed : Edit K) (ok : ed.legal n w)
      (more : Nat → Storage K → Policy K n (ed.apply w) h) : Policy K n w (h+1)

/-- Observe the actual first stopping time without any correctness
or space premise on the run. -/
def Observed (v : Device K) (t : Nat) (E : Storage K) :=
  v.exec t=reply E ∧ ∀ i,i<t → (v.exec i).complete=false

theorem Observed.unique (h : Observed v t D) (g : Observed v u E) : t=u ∧ D=E := by
  have he : t=u := by
    rcases Nat.lt_trichotomy t u with hl|hl|hl
    · have := g.2 t hl
      rw [h.1] at this
      cases this
    · exact hl
    have := h.2 u hl
    rw [g.1] at this
    cases this
  subst u
  have hf := Device.active.inj (h.1.symm.trans g.1)
  exact ⟨rfl,(Stage.done.inj hf).1⟩

def Checked (n b budget : Nat) (v : Device K) (good : Nat → Storage K → Prop) :=
  (∃ t D,Observed v t D) ∧
    ∀ t D,Observed v t D → t≤budget ∧
      (∀ i,i≤t → Ready n b (v.exec i) ∧ Permitted n (v.exec i) ∧ (v.exec i).words≤peakWords n) ∧ good t D

theorem Finishes.checked {good : Nat → Storage K → Prop} (h : Finishes n b v u D)
    (hg : ∀ t,Observed v t D → good t D) : Checked n b u v good := by
  obtain ⟨t,ht,hj,hs⟩ := h.access
  have ho : Observed v t D := ⟨hj.reaches,fun i hi => (hj.before i hi).1⟩
  refine ⟨⟨t,D,ho⟩,?_⟩
  intro t' E he
  obtain ⟨rfl,rfl⟩ := ho.unique he
  exact ⟨ht,hs,hg _ ho⟩

def Follows (C n b : Nat) : {w : List K} → {h : Nat} →
    Storage K → Policy K n w h → Prop
  | _,_,_,.stop => True
  | w,_,D,.send ed _ more =>
    Checked n b (squareRoot C n b) (request D ed) fun t E =>
      Exact (ed.apply w) E.report ∧ Follows C n b E (more t E)

theorem Online.follows (ho : Online K C n b) (p : Policy K n ws h) (hd : Maintains n b D ws) :
    Follows C n b D p := by
  induction p generalizing D with
  | stop => trivial
  | send ed he more ih =>
    obtain ⟨E,hr,hf,hx⟩ := ho.update _ _ hd ed he
    rw [Follows]
    exact hr.checked (fun t _ => ⟨hx,ih t E hf⟩)

def Adaptive (K : Type) [LT K] [DecidableLT K] (C n b : Nat) :=
  ∀ (ws : List K),ws.length≤n → ∀ (h : Nat) (p : Nat → Storage K → Policy K n ws h),
    Checked n b (nearLinear C n) (cold n ws) fun t D =>
      Exact ws D.report ∧ Follows C n b D (p t D)

theorem Online.adaptive (ho : Online K C n b) : Adaptive K C n b := by
  intro ws hw h p
  obtain ⟨D,hr,hd,hx⟩ := ho.preprocess _ hw
  exact hr.checked (fun t _ => ⟨hx,ho.follows (p t D) hd⟩)

theorem adaptive_dynamic_lis :
    ∃ C : Nat,∀ n : Nat,∃ b : Nat,∀ (K : Type)
      [LT K] [DecidableLT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
      [DecidableLE K],Online K C n b ∧ Adaptive K C n b := by
  obtain ⟨C,hc⟩ := dynamic_lis
  refine ⟨C,?_⟩
  intro n
  obtain ⟨b,hb⟩ := hc n
  refine ⟨b,?_⟩
  intro K _ _ _ _ _ _
  exact ⟨hb K,(hb K).adaptive⟩

end DynamicLIS.Square.RAM
