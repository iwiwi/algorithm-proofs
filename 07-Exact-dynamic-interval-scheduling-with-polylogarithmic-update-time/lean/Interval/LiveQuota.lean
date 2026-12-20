module

public import Interval.LiveLayout

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree)
variable {τ : Domain}


/-- The parameters used internally will satisfy this upper width bound. -/
def Narrow (w : Params) := 2^w.w ≤ 2*w.n

def quota (w : Params) (r : Nat) :=
  410000002*Retention.allowance (8*w.n) (2*2^r)

def grants (w : Params) : Frames τ → Nat
  | [] => 0
  | b::bs => quota w b.rank + grants w bs

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Frames τ}
  {p q : Pool τ.T} {f : Fresh} {a r h d c : Nat} {b : Frame τ} {A : List Nat}

theorem quota_mono (w : Params) {i j : Nat} (ij : i ≤ j) : quota w i ≤ quota w j :=
  Nat.mul_le_mul_left _ (Retention.allowance_mono _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) ij)))

theorem quota_next (w : Params) (i : Nat) : 4*quota w i ≤ 3*quota w (i+1) := by
  have h := Retention.allowance_falls (8*w.n) (s:=2*2^i) (t:=2*2^(i+1))
    (by rw [Nat.pow_succ]; omega)
  unfold quota; omega

theorem Layout.budget (l : Layout w.w r s) :
    grants w s ≤ 4*quota w (w.w+1) ∧
    (s ≠ [] → grants w s + 3*quota w r ≤ 4*quota w (w.w+1)) := by
  induction s generalizing r with
  | nil => exact ⟨Nat.zero_le _,fun h => False.elim (h rfl)⟩
  | cons b bs ih =>
    obtain ⟨lo,hi,_,tail⟩ := l
    have := quota_mono w lo
    have := quota_mono w hi
    have := quota_next w b.rank
    rw [grants]
    by_cases nil : bs = []
    · subst bs
      rw [grants]
      exact ⟨by omega,fun _ => by omega⟩
    have := (ih tail).2 nil
    exact ⟨by omega,fun _ => by omega⟩

def stackCap (w : Params) := 14000000000000*w.n

theorem Layout.grants_le (l : Layout w.w r s) (tight : Narrow w) : grants w s ≤ stackCap w := by
  have lim : 2*2^(w.w+1) ≤ 8*w.n := by rw [Nat.pow_succ]; unfold Narrow at tight; omega
  have := Retention.allowance_mono (8*w.n) lim
  have := Retention.diagonal (8*w.n)
  have := l.budget.1
  unfold quota at this
  unfold stackCap
  omega

theorem Bill.frame (e : Bill X f none t p q a h)
    (before : Region X none t p) (after : Region X none t q)
    (bal : t.balanced) (size : t.size ≤ 2*w.n) (load : a ≤ 4*2^r) :
    1+h ≤ quota w r := by
  have vol : Compact.volume t.size ≤ 2*(8*w.n) := by
    have := w.pos
    unfold Compact.volume; omega
  have cost := e.mass_bound before after bal (Nat.le_refl _) (Nat.le_refl _)
  have large : 1 ≤ Retention.allowance (8*w.n) (2*2^r) := by
    have one : 0 < 2^r := Nat.pow_pos (by decide)
    have two := w.pos
    unfold Retention.allowance
    apply Retention.below
    have : 0 < 2*(2*2^r)*(4*(2*(8*w.n))) := Nat.mul_pos (by omega) (by omega)
    omega
  have := Retention.allowance_le (s:=2*2^r) (by omega : a ≤ 2*(2*2^r)) vol
  unfold quota
  omega

theorem frame_load (zone : Region X none t p) (layer : Layer X none t p f b.patch A c)
    (space : A.length ≤ (localJobs X f p).length + 2*a) (fit : b.items.length ≤ 2^b.rank)
    (age : a ≤ 2^b.rank) : A.length+1 ≤ 4*2^b.rank := by
  rw [Frame.items,layer.here.payload.items (ord_jobs zone.order X f)] at fit
  have : 0 < 2^b.rank := Nat.pow_pos (by decide)
  omega

theorem nil_region {z : Fence τ} (axis : Axis X z t) : Region X z t [] :=
  ⟨axis,fun _ m => False.elim (List.not_mem_nil m),.nil,fun _ m =>
    False.elim (List.not_mem_nil m)⟩

end Interval.Live
