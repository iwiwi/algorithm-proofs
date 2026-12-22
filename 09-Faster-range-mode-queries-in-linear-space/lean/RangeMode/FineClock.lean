module

public import RangeMode.FineFinish

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

/-- Compute r, u, and the binary exponent of the fine block. -/
def logCmd (f : Nat) := set 5 (R 4 / K f) ;;ₘ bits 6 7 5 ;;ₘ
  set 6 (R 6-K 1) ;;ₘ bits 7 8 6
def powerCmd := set 6 ((R 4-R 6-((R 6-R 7)+K 2*R 6))/K 2) ;;ₘ set 5 (K 1) ;;ₘ powLoop
def gridCmd (f : Nat) := logCmd f ;;ₘ powerCmd ;;ₘ set 6 (R 5) ;;ₘ set 7 (R 3/R 5)

structure Clock (n B Q L f : Nat)  : Prop extends Shape n B Q where
  log : Q*B=2^L
  len : L≤2*n
  enough : f≤L
  fp : 0<f
  rp : 0<(L/f).log2
  formula : let r := (L/f).log2
            B=2^((L-r-((r-(r.log2+1))+2*r))/2)
  narrow : let r := (L/f).log2
           r+(r-(r.log2+1)+2*r)≤L

variable {n B Q L f : Nat} {r m : Tape}

theorem logs (h : Clock n B Q L f) (h4 : r 4=L) :
    let d := (L/f).log2
    ∃ a, Keep 5 r a ∧ a 6=d ∧ a 7=d.log2+1 ∧
      Exec (cap n) (logCmd f) r m a m (14+6*L) := by
  intro d
  have hn := h.pos
  have hl := h.len
  have h₁ := h.enough
  have h₂ := Nat.div_le_self L f
  have h₃ : 0<d := h.rp
  have h₄ : d≤L := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.div_pos h₁ h.fp))) h₂)
  have h₅ := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.ne_of_gt h₃))
  let a := put r 5 (L/f)
  obtain ⟨b,kb,h6,_,eb⟩ := bits_spec (m:=m) (j:=6) (k:=7) (z:=5) (r:=a)
    hn (Nat.div_pos h₁ h.fp) (by omega) (by decide) (by decide) (by decide) (by simp [a,put])
  change b 6=d+1 at h6
  let u := put b 6 d
  obtain ⟨v,kv,h7,_,ev⟩ := bits_spec (m:=m) (j:=7) (k:=8) (z:=6) (r:=u)
    hn h₃ (by omega) (by decide) (by decide) (by decide) (by simp [u,put])
  have hk : Keep 5 r u := (((Keep.self r 5).edit 5 (L/f)).chain kb).edit 6 d
  refine ⟨v,hk.chain kv,by rw [kv.eq 6]; simp [u,put],h7,
    (Exec.seq (assign (z:=L/f) ?_) (eb.seq (.seq (assign (z:=d) ?_) ev))).le ?_⟩
  all_goals unfold cap at *; try msimp
  all_goals omega

end RangeMode.Fine
