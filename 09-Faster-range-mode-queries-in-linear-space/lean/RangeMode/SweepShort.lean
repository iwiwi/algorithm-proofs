module

public import RangeMode.SweepLists

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen
open Thinner (better better_ok)

def filterCells (s : Screen) := s.words+s.lists
def filterImage (s : Screen) (P : Prefixes) := append s.words (s.write P) (s.prepare P)
def short (s : Screen) (P : Prefixes) (m c : Mem) (i j : Nat) : Work Nat :=
  let R := s.addrList (view m s.words) (s.a.b.anchor i) (s.a.b.anchor j)
  let u := fun a => s.query P m a i j
  Work.charge 128 (better (score P i j) (u c) (better (score P i j) (u R.1) (u R.2)))

theorem short_ok {s : Screen} {P : Prefixes} {m c : Mem} {i j : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hij : i ≤ j) (hj : j < s.a.b.Q)
    (hn : s.trouble P (s.a.b.anchor i) (s.a.b.anchor j) = false)
    (hs : s.Small S) (hm : Agrees s.filterCells m (s.filterImage P))
    (hc : Agrees s.listSize c (s.codes S)) :
    let v := s.short P m c i j
    v.time ≤ 4224+5100000*s.B ∧
    ∀ k < s.U, (S k ∨ k < s.z.d) → s.a.b.good P i j k → s.a.free P (s.a.b.anchor i) k →
      (s.a.graph P).edge (s.a.b.anchor i) (s.a.b.anchor j) k →
        score P i j k ≤ score P i j v.val := by
  have hi := Nat.lt_of_le_of_lt hij hj
  let g := s.a.b.anchor i
  let h := s.a.b.anchor j
  let R := s.addrList (view m s.words) g h
  let u := fun a => s.query P m a i j
  let f := score P i j
  obtain ⟨he,hx,hy,h₁,h₂⟩ := loaded (right_part hm) (Frame.anchor_lt hi) (Frame.anchor_lt hj)
    (Nat.div_le_div_right hij) hn
  obtain ⟨ta,ha⟩ := query_ok hp hi hj he hs (left_part hm) hc
  obtain ⟨tb,hb⟩ := query_ok hp hi hj he hx (left_part hm) h₁
  obtain ⟨tc,hd⟩ := query_ok hp hi hj he hy (left_part hm) h₂
  have hL := better_ok f (u R.1) (u R.2)
  have hR := better_ok f (u c) (better f (u R.1) (u R.2))
  refine ⟨?_,?_⟩
  · change (u c).time ≤ _ at ta
    change (u R.1).time ≤ _ at tb
    change (u R.2).time ≤ _ at tc
    change 128+(2048+(u c).time+(2048+(u R.1).time+(u R.2).time)) ≤ _
    omega
  · intro k hk hl hg hf hh
    rcases hl with hv | hv
    · exact Nat.le_trans (ha _ hk hv hf hh) hR.1
    obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp hg
    rcases Zone.contains (l := s.stageIndex P g h) s.normal hp hv h₃ h₄ hh hf with ht | ht
    · exact Nat.le_trans (hb _ hk ht hf hh) (Nat.le_trans hL.1 hR.2)
    · exact Nat.le_trans (hd _ hk ht hf hh) (Nat.le_trans hL.2 hR.2)

end Screen

end RangeMode.Sweep
