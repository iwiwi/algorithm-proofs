module

public import RangeMode.BandThree

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Stack (q : Common) where
  u : Nat
  f : Nat → Layer q
  T : Nat
  speed : ∀ i ≤ u, (f i).time ≤ T
  top : q.Q*q.B ≤ (f u).H*(f 0).F
  bottom : (f u).D=q.s.U
  gap : ∀ i < u, (f i).F=4*(f (i+1)).F
  guard : ∀ i < u, 8*(q.Q*q.B) ≤ (f i).D*(f i).F
  error : ∀ i ≤ u, 4*((f 0).p.u*q.B) ≤ (f i).F

namespace Stack
variable {q : Common} {s : Stack q}
def F (s : Stack q) (i : Nat) := (s.f i).F
def target (s : Stack q) (h : Nat) := pick s.F (2*h) s.u

theorem selected {n x h : Nat} (hn : n < q.Q*q.B) (hu : n < q.s.U*x)
    (h₁ : h ≤ x) (h₂ : x ≤ s.F 0 → x ≤ h+2*((s.f 0).p.u*q.B)) :
    let v := s.target h
    v.time ≤ 4+32*s.u ∧ v.val ≤ s.u ∧
      ((s.f s.u).suitable n x ∨ (s.f v.val).suitable n x) := by
  obtain ⟨ht,hi,hp,hl⟩ := pick_ok s.F (2*h) s.u
  refine ⟨ht,hi,?_⟩
  by_cases hx : x ≤ s.F 0
  case neg =>
    left; left
    exact Nat.lt_of_lt_of_le hn (Nat.le_trans s.top (Nat.mul_le_mul_left _ (Nat.le_of_not_ge hx)))
  let i := (s.target h).val
  have he : x ≤ (s.f i).F := by
    by_cases hz : i = 0
    · rw [hz]; exact hx
    have hg := s.gap (i-1) (show i-1 < s.u from by change i ≤ s.u at hi; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hg
    have hv : 4*(2*h) < (s.f (i-1)).F := hp (by change 0 < i; omega)
    have := h₂ hx
    have := s.error i hi
    omega
  right; right
  refine ⟨?_,he⟩
  change i ≤ s.u at hi
  rcases Nat.eq_or_lt_of_le hi with hz|hz
  · change n < (s.f i).D*x
    rw [hz,s.bottom]; exact hu
  · have hh : (s.f i).F ≤ 4*(2*h) := hl hz
    have ha := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 8)) (s.guard i hz)
    have hb := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left (s.f i).D
      (by omega : (s.f i).F ≤ 8*x))
    rw [Nat.mul_left_comm (s.f i).D] at hb
    exact Nat.lt_of_mul_lt_mul_left hb

def volume (s : Stack q) (A : List Nat) := storage (s.u+1) fun i => (s.f i).words A
def write (s : Stack q) (A : List Nat) :=
  assemble (s.u+1) (fun i => (s.f i).words A) fun i => (s.f i).image A
def get (s : Stack q) (a : Mem) (i : Nat) := atIndex (s.u+1) a i
theorem get_ok {A : List Nat} {a : Mem} {i : Nat}
    (ha : Agrees (s.volume A) a (s.write A)) (hi : i ≤ s.u) :
    Agrees ((s.f i).words A) (s.get a i) ((s.f i).image A) :=
  index_ok ha (Nat.lt_succ_of_le hi)

end Stack

end RangeMode.Band
