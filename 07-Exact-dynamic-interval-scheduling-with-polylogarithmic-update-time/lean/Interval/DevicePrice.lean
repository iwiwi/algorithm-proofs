module

public import Interval.DeviceProfile

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Device

open Storage (after entry Account Banks)

/-- Resource observations. The four counters after the constant-cost
read include every host allocation, retirement and scratch transfer. -/
def score (a : Action τ) (v : Done τ) (m : Meter) : Result (State τ) :=
  let high := footprint v
  let writes := high-a.old
  ⟨v.state,v.state.cached, m.steps + writes + v.dropped + retired v + 2 +
     m.made + m.cleared + m.acquired + m.released,
    4096*(32 + a.input + high + m.high + a.prior + m.made)⟩

def run (w : Params) (a : Action τ) : Result (State τ) :=
  let p := inspect w a
  match p.1 with
  | .halt v => score a v p.2
  | .live .. => ⟨emptyState τ,0,p.2.steps,p.2.high⟩

def start (w : Params) (xs : Jobs τ) := run w (.start xs)
def edit (w : Params) (s : State τ) (e : Edit τ.T) := run w (.edit s e)
def machine (τ : Domain) : Machine (State τ) τ.T := ⟨start,edit⟩

variable {w : Params} {a : Action τ} {r : Result (State τ)} {v : Done τ}
  {c : Banks τ} {t h d : Nat}

theorem complete (p : Account w a r v c t h d) :
    execute w a = .halt v ∧ run w a = score a v (expected (entry w a) t h) := by
  rw [← erasure,run,measured p]
  exact ⟨rfl,rfl⟩

theorem price (p : Account w a r v c t h d) :
    let x := entry w a
    (run w a).state = r.state ∧ (run w a).answer = r.answer ∧
      (run w a).work = t + d + v.dropped + retired v + 2 +
        Host.made x t + Host.cleared x t + Scratch.acquired x t + Scratch.released x t ∧
      (run w a).peak = 4096*(32 + a.input + c.count + h + a.prior + Host.made x t) := by
  have eq : c.count = footprint v := (Storage.halt_ok p.path.last).2.2
  have sz : footprint v = a.old+d := by rw [p.conservation,p.state]; rfl
  rw [(complete p).2,eq]
  simp only [score,expected,sz,Nat.add_sub_cancel_left]
  exact ⟨p.state.symm,p.answer.symm,trivial,trivial⟩

theorem cost (ok : Host.Prepared w a) (p : Account w a r v c t h d) :
    (run w a).work ≤ 32*r.work ∧ (run w a).peak ≤ r.peak := by
  obtain ⟨_,_,time,space⟩ := price p
  obtain ⟨_,host1,host2,_⟩ := Host.precise ok p
  obtain ⟨scratch1,scratch2⟩ := Scratch.complete p
  have host3 := Host.cap ok p (Nat.le_refl t)
  rw [time,space,p.work,p.peak,Model.fixed]
  constructor <;> omega

/-- Includes within-instruction coexistence of old, returned and new
records, five possible appends and sixteen blocks of local registers. -/
def fits (w : Params) (a : Action τ) (i : Nat) : Prop :=
  let x := entry w a
  let y := after x i
  ∃ q, Storage.valid q y ∧ a.old ≤ q.count ∧
    4096*(q.count + 5 + a.prior + Host.made x (i+1) +
      scratch y + Scratch.reserve y + a.input + 16) ≤ (run w a).peak

theorem inside (p : Account w a r v c t h d) {i : Nat} (lt : i < t) :
    fits w a i := by
  obtain ⟨q,ok,l,rh,_⟩ := p.path.inside lt
  rw [Storage.prior_count] at l
  have host := Host.made_mono (entry w a) (show i+1 ≤ t from lt)
  have tmp := Scratch.overlap p lt
  obtain ⟨_,_,_,space⟩ := price p
  refine ⟨q,ok,l,?_⟩
  rw [space]
  omega

end Device
end Engine
end Interval.Live
