module

public import Two.Tape

@[expose] public section

variable {δ : Nat}

namespace Two

open Keys Machine

/-- A tall enough tree includes the sentinel immediately beyond the jobs. -/
def levels (P : Int) := bits (P*P)

theorem fitsPower (x : Int) : x < (2:Int)^(bits x) := by
  have k := twoBound x.natAbs
  have q := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show x.natAbs.log2+1 ≤ bits x by unfold bits; omega)
  have z : (2:Int)^bits x = ↑((2:Nat)^bits x) := by simp
  rw [z]; omega

theorem levels_range (P : Int) : P*P < 2^levels P := fitsPower _

theorem levels_large {P : Int} (hp : 0 < P) : P < 2^levels P :=
  Int.lt_of_le_of_lt (by
    simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ P by omega) (Int.le_of_lt hp))
    (levels_range P)

namespace Tape

variable {P : Int} {t : Tape}

theorem Within.fit (h : Within P t) : Inside (2^levels P) t.dom := by
  intro k m
  exact ⟨(h.inside _ m).1,Int.lt_trans (h.inside _ m).2 (levels_range P)⟩

end Tape

namespace Machine

open Cell

variable {I : Type} {D : Context I} {P z : I → Int} {t : I → Tape}

def Period.levels (h : Period δ D P) : Word (δ+1) D (fun i => Two.levels (P i)) :=
  (h.read.mul h.read).bits

theorem Period.depth (h : Period δ D P) : Poly D (fun i => Two.levels (P i)) :=
  (h.read.mul h.read).small

end Machine
end Two
