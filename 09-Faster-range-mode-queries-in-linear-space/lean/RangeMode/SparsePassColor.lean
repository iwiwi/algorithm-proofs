module

public import RangeMode.SparsePassBand

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

def modulus (s : Band) (P : Prefixes) (g h c : Nat) :=
  modAt s.t s.a.b.p.D c (s.a.b.quotient P g) (s.a.b.quotient P h)

def label (s : Band) (P : Prefixes) (g m v : Nat) : Vec :=
  fun k => (s.a.b.quotient P g k%m + v)%m

def salt (s : Band) (P : Prefixes) (i g h c : Nat) :=
  let m := s.modulus P g h c
  seed s.t (s.len i) s.U (s.label P g m (c%m)) (s.label P h m 0)

def color (s : Band) (P : Prefixes) (i g m v z : Nat) : Vec :=
  fun k => hash s.t (s.len i) z (s.label P g m v k)
def left (s : Band) (P : Prefixes) (i g m v z : Nat) : Vec :=
  fun k => if s.a.free P g k then s.color P i g m v z k else 2^(s.len i)
def right (s : Band) (P : Prefixes) (i h m z : Nat) := s.color P i h m 0 z

def X (s : Band) (P : Prefixes) (g h c i : Nat) : Vec :=
  let m := s.modulus P g h c
  s.left P i g m (c%m) (s.salt P i g h c)
def Y (s : Band) (P : Prefixes) (g h c i : Nat) : Vec :=
  s.right P i h (s.modulus P g h c) (s.salt P i g h c)

def input (s : Band) (P : Prefixes) (g h c : Nat) (S : Mask) : Sift.Inputs :=
  ⟨S,s.X P g h c,s.Y P g h c⟩

theorem bounds (s : Band) (P : Prefixes) {i : Nat} (hi : i < s.rounds)
    (g h c k : Nat) :
    s.X P g h c i k < (s.stage i).base ∧ s.Y P g h c i k < (s.stage i).base := by
  have hp : 0 < 2^(s.len i) := Nat.pow_pos (by decide)
  have hh (g m v z : Nat) : s.color P i g m v z k < 2^(s.len i) :=
    hash_bound (s.len_le i hi) _ _
  have hb : (s.stage i).base = 2^(s.len i)*2 := Nat.pow_succ _ _
  rw [hb]
  constructor
  · dsimp only [X,left]; split
    · exact Nat.lt_of_lt_of_le (hh ..) (by omega)
    · omega
  · exact Nat.lt_of_lt_of_le (hh ..) (by omega)

theorem hit {s : Band} {P : Prefixes} {g h c k : Nat}
    (hf : s.a.free P g k = true)
    (hc : s.a.b.quotient P g k + c = s.a.b.quotient P h k) (i : Nat) :
    s.X P g h c i k = s.Y P g h c i k := by
  dsimp only [X,Y,left,right,color,label]
  rw [ite_eq_left hf,Nat.add_zero,Nat.mod_mod,← Nat.add_mod,hc]

def collisions (s : Band) (P : Prefixes) (g h c i : Nat) :=
  let m := s.modulus P g h c
  agreeErr s.t (s.len i) (s.label P g m (c%m)) (s.label P h m 0) (s.salt P i g h c)

theorem collision_bound (s : Band) (P : Prefixes) {i : Nat} (hi : i < s.rounds) (g h c : Nat) :
    weight s.U (s.collisions P g h c i) * 2^(s.l+i) ≤ 48*s.D := by
  let m := s.modulus P g h c
  have hm : 0 < m ∧ m < 2^s.t := mod_range s.tp _ _ _ _
  have hb (g v : Nat) : Deep.Bounded s.U s.t (s.label P g m v) :=
    fun _ _ => Nat.lt_trans (Nat.mod_lt _ hm.1) hm.2
  have he : 2^(s.len i)*weight s.U (s.collisions P g h c i) ≤ 6*s.U :=
    seed_ok (s.len_le i hi) (hb g (c%m)) (hb h 0)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^s.l)
  rw [len,Nat.pow_add 2 (s.l+i),U] at he
  rw [Nat.mul_assoc,Nat.mul_comm]
  exact Nat.le_trans he (Nat.le_of_eq (by rw [← Nat.mul_assoc 6,← Nat.mul_assoc]))

end Band

end RangeMode.SparsePass
