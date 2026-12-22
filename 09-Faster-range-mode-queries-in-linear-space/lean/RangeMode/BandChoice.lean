module

public import RangeMode.BandStack

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open RangeMode.Span (better_fits better_freq)
namespace Stack
variable {q : Common} {s : Stack q}

def choose (s : Stack q) (P : Prefixes) (K : Keys) (a : Mem) (i j : Nat) : Work Best :=
  let h := (s.f 0).p.seek (s.get a 0) i j
  let r := s.target h.val.freq
  let go := fun l => (s.f l).query P K (s.get a l) i j
  Work.charge (512+h.time+r.time) (RangeMode.Span.better (go s.u) (go r.val))

def time (s : Stack q) := 536+32*s.u+3*s.T

theorem choose_ok {A : List Nat} {a : Mem} {i j : Nat}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (ha : Agrees (s.volume A) a (s.write A)) (hu : A.length < q.s.U*high A q.B i j) :
    let v := s.choose (q.P A) (q.p.key A) a i j
    Opt A (i*q.B) (j*q.B) v.val ∧ v.time ≤ s.time := by
  let h := (s.f 0).p.seek (s.get a 0) i j
  let r := s.target h.val.freq
  let go := fun l => (s.f l).query (q.P A) (q.p.key A) (s.get a l) i j
  have hh : (s.f 0).p.Correct A i j h := Ladder.Span.seek_ok hij
    (by rw [(s.f 0).eqQ]; exact hj) (left_part (get_ok ha (Nat.zero_le _)))
  have he := (s.f 0).p.bound A i j
  rw [(s.f 0).eqB] at he
  have ht := hh.exact
  have hy : (s.f 0).p.z.F = s.F 0 := rfl
  rw [hy] at ht
  obtain ⟨hr,hr',hv⟩ := selected (s := s) (h := h.val.freq) hn hu (by omega) (by omega)
  obtain ⟨h₁,t₁,a₁⟩ := Layer.query_ok hn hij hj (get_ok ha (Nat.le_refl _))
  obtain ⟨h₂,t₂,a₂⟩ := Layer.query_ok hn hij hj (get_ok ha hr')
  let out := RangeMode.Span.better (go s.u) (go r.val)
  have hf : Fits (Ladder.mass A q.B i j) out.val := better_fits h₁ h₂
  refine ⟨⟨hf,Nat.le_antisymm (Nat.le_trans hf (mass_top ..)) ?_⟩,?_⟩
  · change high A q.B i j ≤ out.val.freq
    rw [show out=RangeMode.Span.better (go s.u) (go r.val) from rfl,better_freq]
    exact hv.elim (fun hx => Nat.le_trans (a₁ hx) (Nat.le_max_left _ _))
      (fun hx => Nat.le_trans (a₂ hx) (Nat.le_max_right _ _))
  · have th := Nat.le_trans hh.time (Nat.le_trans
      (by unfold Layer.time; omega) (s.speed 0 (Nat.zero_le _)))
    have tb : (go s.u).time ≤ s.T := Nat.le_trans t₁ (s.speed _ (Nat.le_refl _))
    have tc : (go r.val).time ≤ s.T := Nat.le_trans t₂ (s.speed _ hr')
    change r.time ≤ _ at hr
    change 512+h.time+r.time+((go s.u).time+(go r.val).time+20) ≤ _
    unfold time; omega

end Stack

end RangeMode.Band
