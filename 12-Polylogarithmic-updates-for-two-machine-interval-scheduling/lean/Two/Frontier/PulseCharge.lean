module
public import Two.Frontier.Pulses

@[expose] public section
namespace Two
open Keys Agenda

/-- Sum the unweighted final spans, so there is no height factor here. -/
theorem discarded {H x jn w : Nat} {d : Agenda} {a : Sizes} {weight : Nat → Nat}
    {k : Nat} (p : Large H)
    (u : ∀ j, k < j → j ≤ d.len → weight j ≤ amp H x jn (d.span a j))
    (v : portion k (d.span a) d.len ≤ w) :
    portion k weight d.len ≤ amp H (x+3) jn w := by
  have b := portion_le u
  unfold amp at b
  rw [portion_mul] at b
  exact Nat.le_trans b (Nat.le_trans (amp_mono H x jn v) (p.raise (by omega) (Nat.le_refl _) _))

namespace Relay

theorem plainBound (H : Nat) (d : Agenda) (x f : Sizes) (i : Nat)
    (b : ∀ j, i < j → j ≤ d.len → H*f j ≤ 2*(x j+d.after x j)) :
    H*portion i f d.len ≤ 2*portion i (fun j => x j+d.after x j) d.len := by
  rw [←portion_mul,←portion_mul]
  exact portion_le b

def allowance (d : Agenda) (x f : Sizes) (H i : Nat) :=
  H + amp H 15 0 (H*d.after x i+d.age x i) + H*portion i f d.len

variable {H i k a n : Nat} {d e : Agenda} {x : Sizes}

theorem cap (_p : Large H) (v : d.Valid H) (f : Sizes)
    (b : ∀ j, i < j → j ≤ d.len → H*f j ≤ 2*(x j+d.after x j)) :
    allowance d x f H i ≤ H*(amp H 16 0 (d.after x i)+1) := by
  have r := Nat.le_trans (plainBound H d x f i b) (Nat.mul_le_mul_left _ (v.plain x i))
  have := v.hi x i
  unfold allowance
  rw [Nat.mul_add H,Nat.mul_one,amp_scale]
  simp only [amp,Nat.pow_zero,Nat.mul_one]
  omega

/-- Only the genuinely local signals are needed outside the raw sample.
Each retained position incurs a constant per actual edit, in addition
to the increase in its local account. -/
def extra (i k : Nat) (issues : Nat → Keys) (fresh : Keys) :=
  (stockpile i issues (k+1)).union fresh

theorem cost (old now : Sizes) (issues : Nat → Keys) (fresh : Keys)
    (t : i ≤ k)
    (small : ∀ j, i < j → j ≤ k → (issues j).size + old j ≤ now j + 5000*n)
    (last : (issues (k+1)).size ≤ now (k+1)+5000*n)
    (unit : fresh.size ≤ a) :
    (extra i k issues fresh).size + portion i old k ≤
    portion i now (k+1) + 5000*(n*(k+1))+a := by
  have b := portion_le (f:=fun j => (issues j).size+old j)
    (g:=fun j => now j+5000*n) small
  rw [portion_add,portion_add,portion_const] at b
  have c := stockpileSize i (k+1) issues
  rw [portion_succ _ t] at c ⊢
  have := card_union (stockpile i issues (k+1)) fresh
  have m : (k-i)*(5000*n)+5000*n ≤ 5000*(n*(k+1)) := by
    rw [←Nat.succ_mul, Nat.mul_comm (k-i+1),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  unfold extra
  omega

theorem budget (old now : Sizes) (issues : Nat → Keys) (fresh : Keys)
    (v : Next H d e k) (h : i ≤ k)
    (b : ∀ j, k < j → j ≤ d.len → H*old j ≤ 2*(x j+d.after x j))
    (hold : n*H ≤ a)
    (small : ∀ j, i < j → j ≤ k → (issues j).size + old j ≤ now j + 5000*n)
    (last : (issues (k+1)).size ≤ now (k+1)+5000*n)
    (unit : fresh.size ≤ a) :
    allowance d x old H i+H*(extra i k issues fresh).size ≤
      allowance e (d.renew x k a) now H i := by
  have b₀ := plainBound H d x old k b
  rw [plainSum] at b₀
  have j := Nat.mul_le_mul_left H (cost old now issues fresh h small last unit)
  rw [Nat.mul_add H,Nat.mul_add H,Nat.mul_add H] at j
  rw [Nat.mul_left_comm H 5000,←Nat.mul_assoc H n,Nat.mul_comm H n, Nat.mul_comm (n*H)] at j
  have := Nat.mul_le_mul_left (k+1) hold
  have := v.earn x a h
  unfold allowance
  rw [portion_split _ h v.stop,v.len,v.added _ _ h,Nat.mul_add H,Nat.mul_add H]
  simp only [amp,Nat.pow_zero,Nat.mul_one]
  omega

end Relay

namespace Station

/-- The third source of the middle set. The other two sources project
from the left and right child tags at the preceding time position. -/
def localMid (P : Int) (s : Station) :=
  transmit P (fun x => s.prior.duo.f (Duo.through P s.left.duo s.right.duo x)) s.right.book.base

def bill (P : Int) (s : Station) :=
  s.level.base.size + (s.localMid P).size

theorem localSize (P : Int) (s : Station) : (s.localMid P).size ≤ s.right.book.base.size :=
  transmit_size ..

theorem Step.localMid {P : Int} {b : Bool} {s t : Station} {q : Toll}
    (hp : 0 < P) (z : Step P b s t q) :
    ((t.localMid P).diff (s.localMid P)).size+(s.localMid P).size ≤
      (t.localMid P).size + Toll.firstPrice q := by
  have g := ((z.right.first.flip hp).before hp (z.left.first.round hp)).before hp z.prior.first.free
  have h := (g.sent hp z.right.book.1).gains
  exact Nat.le_trans h (Nat.add_le_add_left (by unfold Toll.firstPrice; omega) _)

end Station
end Two
