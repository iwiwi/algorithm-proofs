module

public import RangeMode.LadderArray

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

structure Series where
  p : Base
  v : Nat
  f : Nat → Level p
  z : Path
  b : Nat
  pages : Nat
  T : Nat
  enabled : p.b.Enabled
  fine : z.F = (f v).F
  fineB : z.B = p.B
  fineQ : z.q = p.b.Q
  micro : p.B = 2^b
  cells : pages*p.b.p.t*p.b.p.t = p.d*p.b.Q
  ratio : ∀ l < v, (f l).F = 2*(f (l+1)).F
  width : ∀ l ≤ v, 4*((f 0).s.u*p.B) ≤ (f l).F
  budget : ∀ l ≤ v, 4*(p.b.Q*p.B) ≤ (f l).U*(f l).F
  speed : ∀ l ≤ v, (f l).time ≤ T

namespace Series

def F (s : Series) (l : Nat) := (s.f l).F
def target (s : Series) (h : Nat) := pick s.F h (s.v+1)

theorem select_layer {s : Series} {n x h : Nat} (hn : n < s.p.b.Q*s.p.B)
    (hx : x ≤ s.F 0) (he : h ≤ x ∧ x ≤ h+2*((s.f 0).s.u*s.p.B)) :
    let r := s.target h
    r.time ≤ 4+32*(s.v+1) ∧ (r.val ≤ s.v →
      x ≤ (s.f r.val).F ∧ n < (s.f r.val).U*x) ∧ (s.v < r.val → x ≤ s.z.F) := by
  obtain ⟨ht,hr,ha,hb⟩ := pick_ok s.F h (s.v+1)
  refine ⟨ht,?_,?_⟩
  · let l := (s.target h).val
    intro hl
    change l ≤ s.v at hl
    have hu := s.width l hl
    constructor
    · by_cases h₀ : l = 0
      · change x ≤ (s.f l).F
        rw [h₀]; exact hx
      · have hh : 4*h < (s.f (l-1)).F := ha (by change 0 < l; omega)
        rw [s.ratio (l-1) (by omega),show l-1+1=l by omega] at hh
        change x ≤ (s.f l).F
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
    rw [s.fine]; have := s.width s.v (Nat.le_refl _)
    omega

def ls (s : Series) := storage (s.v+1) fun i => (s.f i).words
def levels (s : Series) (A : List Nat) :=
  assemble (s.v+1) (fun i => (s.f i).words) fun i => (s.f i).write A
def get (s : Series) (m : Mem) (i : Nat) := atIndex (s.v+1) m i

theorem get_ok {s : Series} {A : List Nat} {m : Mem} {l : Nat}
    (hm : Agrees s.ls m (s.levels A)) (hl : l ≤ s.v) :
    Agrees (s.f l).words (s.get m l) ((s.f l).write A) :=
  index_ok hm (Nat.lt_succ_of_le hl)

end Series

end RangeMode.Ladder
