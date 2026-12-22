module

public import RangeMode.ThinnerJoined

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

structure Board where
  p : Common
  v : Nat
  f : Nat → Level p
  z : Path
  b : Nat
  pages : Nat
  T : Nat
  whole : (f 0).whole = true
  fine : z.F = (f v).F
  fineB : z.B = p.B
  fineQ : z.q = p.Q
  micro : p.B = 2^b
  cells : pages*p.a.b.p.t*p.a.b.p.t = p.p.d*p.Q
  ratio : ∀ l < v, (f l).F = 2*(f (l+1)).F
  width : ∀ l ≤ v, 4*((f 0).p.u*p.B) ≤ (f l).F
  budget : ∀ l ≤ v, 4*(p.Q*p.B) ≤ (f l).U*(f l).F
  speed : ∀ l ≤ v, (f l).time ≤ T

namespace Board

def F (s : Board) (l : Nat) := (s.f l).F
def target (s : Board) (h : Nat) := pick s.F h (s.v+1)

theorem top (s : Board) {l : Nat} (h : l ≤ s.v) : (s.f l).F ≤ s.F 0 := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih =>
    have := ih (by omega)
    have := s.ratio l h
    omega

theorem select_layer {s : Board} {n x h : Nat} (hn : n < s.p.Q*s.p.B)
    (he : h ≤ x ∧ (x ≤ h+2*((s.f 0).p.u*s.p.B) ∨ h = s.F 0)) :
    let r := s.target h
    r.time ≤ 4+32*(s.v+1) ∧ (r.val ≤ s.v →
      (x ≤ (s.f r.val).F ∨ (s.f r.val).whole = true) ∧ n < (s.f r.val).U*x) ∧ (s.v < r.val → x ≤ s.z.F) := by
  obtain ⟨ht,hr,ha,hb⟩ := pick_ok s.F h (s.v+1)
  refine ⟨ht,?_,?_⟩
  · let l := (s.target h).val
    intro hl
    change l ≤ s.v at hl
    have hu := s.width l hl
    constructor
    · by_cases h₀ : l = 0
      · right; change (s.f l).whole = true
        rw [h₀]; exact s.whole
      · have hh : 4*h < (s.f (l-1)).F := ha (by change 0 < l; omega)
        rw [s.ratio (l-1) (by omega),show l-1+1=l by omega] at hh
        have := s.top (l := l-1) (by omega)
        rw [s.ratio (l-1) (by omega),show l-1+1=l by omega] at this
        left; change x ≤ (s.f l).F
        omega
    · have hh : (s.f l).F ≤ 4*h := hb (by change l < s.v+1; omega)
      have hw := Nat.le_trans (s.budget l hl)
        (Nat.mul_le_mul_left _ (show (s.f l).F ≤ 4*x by omega))
      rw [Nat.mul_left_comm (s.f l).U 4 x] at hw
      change n < (s.f l).U*x
      omega
  · intro hl
    have hh := ha (by unfold target at hl; omega)
    have ha' : (pick s.F h (s.v+1)).val-1 = s.v := by unfold target at hl; omega
    rw [ha',F] at hh
    have := s.top (Nat.le_refl _)
    rw [s.fine]; have := s.width s.v (Nat.le_refl _)
    omega

def ls (s : Board) := storage (s.v+1) fun i => (s.f i).words
def levels (s : Board) (A : List Nat) :=
  assemble (s.v+1) (fun i => (s.f i).words) fun i => (s.f i).write A
def get (s : Board) (m : Mem) (i : Nat) := atIndex (s.v+1) m i

theorem get_ok {s : Board} {A : List Nat} {m : Mem} {l : Nat}
    (hm : Agrees s.ls m (s.levels A)) (hl : l ≤ s.v) :
    Agrees (s.f l).words (s.get m l) ((s.f l).write A) :=
  index_ok hm (Nat.lt_succ_of_le hl)

end Board

end RangeMode.Thinner
