module

public import RangeMode.SweepJoined

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

structure Board where
  p : Common
  f : Level p
  z : Path
  b : Nat
  pages : Nat
  fine : p.Q*p.B ≤ p.s.U*z.F
  fineB : z.B = p.B
  fineQ : z.q = p.Q
  micro : p.B = 2^b
  cells : pages*p.s.t*p.s.t*p.s.t*p.s.t = p.p.d*p.Q

namespace Board

def small (s : Board) (a : Positions.Access) (m : Mem) (n i j : Nat) : Work Best :=
  let v := s.z.capped m i j
  Work.charge (160+v.time)
    (if v.val = 0 then ⟨⟨0,0⟩,4⟩ else Interior.restore a n s.b i (s.z.read m i v.val) v.val)

def shortTime (s : Board) := 230 + 138*(s.z.h+1) + 84*s.p.B

theorem small_ok {s : Board} {A : List Nat} {i j : Nat} {m : Mem} {a : Positions.Access}
    (ha : Positions.Correct A a) (hm : Agrees s.z.lc m (s.z.table A))
    (hi : i < s.p.Q) (hj : j < s.p.Q) (hr : j*s.p.B ≤ A.length) (hf : high A s.p.B i j ≤ s.z.F) :
    let v := s.small a m A.length i j
    Opt A (i*s.p.B) (j*s.p.B) v.val ∧ v.time ≤ s.shortTime := by
  rw [← s.fineQ] at hi hj
  have hu := Path.capped_ok hm hi hj
  have hs := s.z.capped_time m i j
  have he : s.z.raw A i j = high A s.p.B i j := by
    rw [Path.raw,s.fineB]; exact Nat.min_eq_right hf
  simp only [small,hu,shortTime]
  split
  · rename_i h
    exact ⟨⟨Nat.zero_le _,h.symm.trans he⟩,by dsimp only [Work.charge]; omega⟩
  · rename_i h
    have hp : 0 < s.z.raw A i j := by omega
    obtain ⟨hk,hv,hz⟩ := Path.first_read_spec hm hi hj hp (Nat.le_refl _)
    have hv' (k : Nat) : s.z.raw A i k = Interior.raw A s.z.h s.b i k := by
      rw [Path.raw,s.fineB,s.micro]; rfl
    have hd := he.symm
    unfold high at hd
    rw [s.micro] at hd hr ⊢
    rw [hv' (s.z.read m i (s.z.raw A i j))] at hv
    obtain ⟨ho,ht⟩ := Interior.restore_spec ha hr hp hd hk hv
      (fun k h => by rw [← hv' k]; exact hz k h)
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

def choose (s : Board) (P : Prefixes) (K : Keys) (a : Positions.Access) (common low m : Mem)
    (n i j : Nat) : Work Best :=
  let h := s.z.capped low i j
  Work.charge (256+h.time)
    (if s.z.F ≤ h.val then s.f.query P K common m i j else s.small a low n i j)

def choiceTime (s : Board) := 512+512*(s.z.h+1)+s.f.time+s.shortTime

theorem choose_ok {s : Board} {A : List Nat} {i j : Nat} {common low m : Mem} {a : Positions.Access}
    (hn : A.length < s.p.Q*s.p.B) (ha : Positions.Correct A a)
    (hm : Agrees (s.p.words A) common (s.p.write A))
    (hl : Agrees s.z.lc low (s.z.table A)) (hw : Agrees s.f.words m (s.f.write A))
    (hij : i ≤ j) (hj : j < s.p.Q) (hr : j*s.p.B ≤ A.length) :
    let v := s.choose (s.p.P A) (s.p.p.key A) a common low m A.length i j
    Opt A (i*s.p.B) (j*s.p.B) v.val ∧ v.time ≤ s.choiceTime := by
  have hi := Nat.lt_of_le_of_lt hij hj
  have hu := Path.capped_ok hl (by rw [s.fineQ]; exact hi : i < s.z.q)
    (by rw [s.fineQ]; exact hj : j < s.z.q)
  have ht := s.z.capped_time low i j
  rw [Path.raw,s.fineB] at hu
  change (s.z.capped low i j).val = min s.z.F (high A s.p.B i j) at hu
  simp only [choose,choiceTime]
  split
  · rename_i he
    have hh := Nat.lt_of_lt_of_le hn (Nat.le_trans s.fine
      (Nat.mul_le_mul_left _ (by omega : s.z.F ≤ high A s.p.B i j)))
    obtain ⟨ho,ht'⟩ := Level.query_ok hn hij hj hm hw hh
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩
  · obtain ⟨ho,ht'⟩ := small_ok ha hl hi hj hr (by omega)
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

end Board

end RangeMode.Sweep
