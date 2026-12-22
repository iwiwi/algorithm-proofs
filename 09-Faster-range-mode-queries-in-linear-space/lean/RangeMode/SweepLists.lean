module

public import RangeMode.SweepReserve

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

def stageIndex (s : Screen) (P : Prefixes) (g h : Nat) := s.z.phaseIndex P s.delay g h
def pointer (s : Screen) (P : Prefixes) (g h : Nat) :=
  let l := s.stageIndex P g h
  pair s.z.types l (s.z.code P l g h)

def refs (s : Screen) := s.z.G*s.z.G
def rWidth (s : Screen) := s.z.types*s.listSize
def rowArea (s : Screen) := s.z.G*s.listSize
def perPhase (s : Screen) := s.rowArea+s.z.G*s.rWidth
def lists (s : Screen) := s.refs+s.delay*s.perPhase

def dictionary (s : Screen) (P : Prefixes) (l : Nat) :=
  append s.rowArea (pack s.listSize fun g => s.codes (s.z.patch P l g))
    (pack s.rWidth fun h => pack s.listSize fun c => s.codes (s.z.lookup P l h c))

def prepare (s : Screen) (P : Prefixes) :=
  append s.refs (pack s.z.G fun g h => s.pointer P g h)
    (pack s.perPhase (s.dictionary P))

def addrList (s : Screen) (m : Mem) (g h : Nat) : Mem × Mem :=
  let f := (view m (g*s.z.G) h).toNat
  let b := view (view m s.refs) ((f / s.z.types)*s.perPhase)
  (view b (g*s.listSize), view (view (view b s.rowArea) (h*s.rWidth)) ((f%s.z.types)*s.listSize))

theorem loaded {s : Screen} {m : Mem} {P : Prefixes} {g h : Nat}
    (hm : Agrees s.lists m (s.prepare P))
    (hg : g < s.z.G) (hh : h < s.z.G) (hgh : g ≤ h) (hn : s.trouble P g h = false) :
    let l := s.stageIndex P g h
    let R := s.addrList m g h
    let X := s.z.patch P l g
    let Y := s.z.lookup P l h (s.z.code P l g h)
    s.a.escape P g h ≤ s.B ∧ s.Small X ∧ s.Small Y ∧
      Agrees s.listSize R.1 (s.codes X) ∧ Agrees s.listSize R.2 (s.codes Y) := by
  obtain ⟨hb,hr⟩ := Bool.or_eq_false_iff.mp hn
  have ho : s.z.ok P g h := by
    simp only [Zone.ok,Zone.left,Zone.right,s.normal,Bool.false_eq_true,ite_false,s.aligned]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hgh,by rw [show s.z.a.bad P s.z.B g h = false from hb]; rfl⟩
  obtain ⟨hl,hu⟩ := Zone.phase_spec ho hr
  have ha : (view m (g*s.z.G) h).toNat = s.pointer P g h := by
    rw [pack_at (left_part hm) hg h hh]; rfl
  have hv := pack_at (right_part hm) hl
  have hx := pack_at (left_part hv) hg
  have hc := s.z.code_lt P (s.stageIndex P g h) g h
  have hy := pack_at (pack_at (right_part hv) hh) hc
  refine ⟨Ref.Core.thin hb,?_,Zone.list_size hu,?_,?_⟩
  · apply Nat.le_trans (s.z.patch_small ..)
    rw [s.aligned,Nat.mul_assoc 9]; exact Nat.le_mul_of_pos_left _ (by decide)
  · simp only [addrList,ha,pointer,pair_fst hc]; exact hx
  · simp only [addrList,ha,pointer,pair_fst hc,pair_snd hc]; exact hy

end Screen

end RangeMode.Sweep
