module

public import DynamicLIS.RamAdaptive
public import DynamicLIS.RamContents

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

variable {v v' v'' : Device K}

variable {code : Layout} {unit : Processor K} {P : List Code} {C : Nat}

variable {s₀ : Engine K} {post : Nat → Storage K → Prop}

/-- The observable event depends only on the first stop of the
numeric machine. In particular, there is no correctness premise. -/
def Reply (code : Layout) (s : Engine K) (t : Nat) (D : Storage K) :=
  s.runFor code t=.done D D.report ∧ ∀ i,i<t → (s.runFor code i).complete=false

theorem Reply.unique (h : Reply code s₀ t D) (g : Reply code s₀ u E) : t=u ∧ D=E := by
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
  exact ⟨rfl,(Engine.done.inj (h.1.symm.trans g.1)).1⟩

/-- The ghost decoding supplies the active prefix and write guards.
The word count and the numeric program counter bounds are direct
statements about the numeric state. -/
structure Audited (code : Layout) (n b : Nat) (s : Engine K) : Prop where
  memory : s.words code≤peakWords n
  contents : s.packed (limit b)
  control : s.control code (limit b)
  access : ∃ v,s=v.lower program ∧ Ready n b v ∧ Permitted n v

def Costed (code : Layout) (n b : Nat) (s : Engine K) (budget : Nat)
    (post : Nat → Storage K → Prop) :=
  (∃ t D,Reply code s t D) ∧
    ∀ t D,Reply code s t D → t≤budget ∧
      (∀ i,i≤t → Audited code n b (s.runFor code i)) ∧ post t D

theorem Costed.map {p' : Nat → Storage K → Prop}
    (h : Costed code n b s₀ u post) (f : ∀ t D,post t D → p' t D) :
    Costed code n b s₀ u p' := by
  refine ⟨h.1,?_⟩
  intro t D ho
  obtain ⟨ht,hi,hp⟩ := h.2 t D ho
  exact ⟨ht,hi,f t D hp⟩

theorem Costed.map_packed {p' : Nat → Storage K → Prop}
    (h : Costed code n b s₀ u post) (f : ∀ t D,D.packed (limit b) → post t D → p' t D) :
    Costed code n b s₀ u p' := by
  refine ⟨h.1,?_⟩
  intro t D ho
  obtain ⟨ht,hi,hp⟩ := h.2 t D ho
  have hs := (hi t (Nat.le_refl _)).contents
  rw [ho.1] at hs
  exact ⟨ht,hi,f t D hs hp⟩

theorem Checked.lower (h : Checked n b u v post) (hs : PackedDevice (limit b) v) :
    Costed (link program) n b (v.lower program) u post := by
  obtain ⟨t,D,ho⟩ := h.1
  obtain ⟨ht,hi,hp⟩ := h.2 t D ho
  have hj : Trail n b v t (reply D) :=
    ⟨ho.1,fun i hlt => ⟨ho.2 i hlt,(hi i (Nat.le_of_lt hlt)).1⟩⟩
  have he : Reply (link program) (v.lower program) t D := by
    constructor
    · rw [hj.lower (Nat.le_refl _),ho.1];rfl
    intro i hlt
    rw [hj.lower (Nat.le_of_lt hlt),Device.lower_complete]
    exact ho.2 i hlt
  refine ⟨⟨t,D,he⟩,?_⟩
  intro t' E he'
  obtain ⟨rfl,rfl⟩ := he.unique he'
  refine ⟨ht,?_,hp⟩
  intro i hle
  obtain ⟨h₁,h₂,h₃⟩ := hi i hle
  rw [hj.lower hle]
  have hc := hs.follows (n:=n) (t:=t) (fun j hj => (hi j hj).1) hle
  exact ⟨Nat.le_trans (Device.lower_peak _) h₃,hc.lower _,h₁.lower_control,_,rfl,h₁,h₂⟩

end DynamicLIS.Square.RAM
