module

public import Interval.DeviceVerified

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

/-- A read-only fold over public outputs. This total does not have
to fit in any word kept between calls. -/
def usage (w : Params) (r : Result (State τ)) : List (Edit τ.T) → Usage
  | [] => ⟨r.work,r.peak,outstanding r.state⟩
  | e::es =>
    let u := usage w (edit w r.state e) es
    ⟨r.work+u.work,max r.peak u.peak,u.disposal⟩

theorem aggregate {w : Params} {xs : Jobs τ} {a : Action τ} {budget : Nat}
    {es : List (Edit τ.T)} (h : Verified w xs a budget es) :
    let u := usage w (run w a) es
    u.work+u.disposal ≤ budget ∧ u.peak ≤ limit*w.n := by
  induction es generalizing xs a budget with
  | nil =>
    change Current w xs a budget [] at h
    exact ⟨h.pay,h.peak⟩
  | cons e es ih =>
    obtain ⟨now,next⟩ := h
    have := now.peak
    have := now.pay
    obtain ⟨v,p⟩ := ih next
    simp only [usage,edit]
    omega

theorem width_bound (n : Nat) :
    32*(4096*Width.span n) < 2^(97+4*(n.log2+1)) := by
  rw [show 97+4*(n.log2+1) = 5 + (92+4*(n.log2+1)) by omega,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Engine.width_bound n) (by decide : 0 < 32)

/-- One fixed capacity suffices for any number of legal updates,
including deletions of duplicate coordinates and handle reuse.
All resources are charged on the same underlying execution. -/
theorem deterministic (n : Nat) (pos : 0 < n) (xs : Jobs τ) (es : List (Edit τ.T))
    (valid : Valid n xs) (legal : LegalStream n xs es) :
    let w := byCapacity n pos
    let budget := limit*(n.log2+2)*(xs.length+1) + limit*(n.log2+2)^3*es.length
    let r := start w xs
    let u := usage w r es
    Verified w xs (.start xs) budget es ∧
    answerChecks (machine τ) w (limit*n) xs r budget es ∧
    u.work+u.disposal ≤ budget ∧ u.peak ≤ limit*n ∧
    32*(4096*Width.span n) < 2^(97+4*(n.log2+1)) := by
  have ok := verified (byCapacity n pos) xs es valid legal
  exact ⟨ok,checks ok,(aggregate ok).1,(aggregate ok).2,width_bound n⟩


end Device
end Engine
end Interval.Live
