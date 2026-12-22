module

public import RangeMode.LadderSeries

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Series

def small (s : Series) (a : Positions.Access) (m : Mem) (n i j : Nat) : Work Best :=
  let v := s.z.capped m i j
  Work.charge (160+v.time)
    (if v.val = 0 then ⟨⟨0,0⟩,4⟩ else Interior.restore a n s.b i (s.z.read m i v.val) v.val)

def shortTime (s : Series) := 230 + 138*(s.z.h+1) + 84*s.p.B

theorem small_ok {s : Series} {A : List Nat} {i j : Nat} {m : Mem} {a : Positions.Access}
    (ha : Positions.Correct A a) (hm : Agrees s.z.lc m (s.z.table A))
    (hi : i < s.p.b.Q) (hj : j < s.p.b.Q) (hr : j*s.p.B ≤ A.length) (hf : high A s.p.B i j ≤ s.z.F) :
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

def choose (s : Series) (P : Prefixes) (K : Keys) (a : Positions.Access) (menus low m : Mem)
    (n i j : Nat) : Work Best :=
  let h := (s.f 0).s.seek (s.get m 0) i j
  let r := s.target h.val.freq
  Work.charge (256+h.time+r.time)
    (if r.val ≤ s.v then (s.f r.val).query P K menus (s.get m r.val) i j
     else s.small a low n i j)

def choiceTime (s : Series) := 260+32*(s.v+1)+2*s.T+s.shortTime

theorem choose_ok {s : Series} {A : List Nat} {i j : Nat} {menus low m : Mem} {a : Positions.Access}
    (hn : A.length < s.p.b.Q*s.p.B) (ha : Positions.Correct A a)
    (hm : Agrees (s.p.b.p.G*s.p.B) menus (s.p.menus (s.p.matrix A)))
    (hl : Agrees s.z.lc low (s.z.table A)) (hw : Agrees s.ls m (s.levels A))
    (hij : i ≤ j) (hj : j < s.p.b.Q) (hr : j*s.p.B ≤ A.length) (hf : high A s.p.B i j ≤ s.F 0) :
    let v := s.choose (s.p.matrix A) (s.p.key A) a menus low m A.length i j
    Opt A (i*s.p.B) (j*s.p.B) v.val ∧ v.time ≤ s.choiceTime := by
  obtain ⟨th,he⟩ := Level.estimate hij hj (get_ok hw (Nat.zero_le _)) hf
  have ht : ((s.f 0).s.seek (s.get m 0) i j).time ≤ s.T :=
    Nat.le_trans th (Nat.le_trans (by unfold Level.time; omega) (s.speed 0 (Nat.zero_le _)))
  obtain ⟨tr,h₁,h₂⟩ := select_layer hn hf he
  simp only [choose,choiceTime]
  split
  · rename_i h
    obtain ⟨hc,hu⟩ := h₁ h
    obtain ⟨ho,ht'⟩ := Level.query_ok s.enabled hn hij hj hm (get_ok hw h) hc hu
    have tc := Nat.le_trans ht' (s.speed _ h)
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩
  · rename_i h
    obtain ⟨ho,ht'⟩ := small_ok ha hl (Nat.lt_of_le_of_lt hij hj) hj hr (h₂ (Nat.lt_of_not_ge h))
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

end Series

end RangeMode.Ladder
