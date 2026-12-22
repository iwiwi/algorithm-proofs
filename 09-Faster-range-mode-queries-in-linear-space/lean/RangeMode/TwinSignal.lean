module

public import RangeMode.TwinRecords

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

theorem common_size {p : Grid} {P : Prefixes} {g h z : Nat}
    (hp : p.a.b.Monotone P) (hl : p.lost P g h = false) (hz : z < 4) :
    weight p.bins.span (p.common P g h z) ≤ 8*p.bins.B := by
  have hk (k : Nat) (he : p.common P g h z k) : k < p.U :=
    Nat.lt_of_lt_of_le (limit (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1) p.contained
  rw [trim p.sp hk,p.eqB]
  have h₀ : 0 < p.s.rounds := Nat.zero_lt_one
  apply Nat.le_trans _ (Screen.survivors (s := p.s) hp h₀ hz
    (Ref.Core.thin (free hl)) (p.mask P true h g))
  apply count_le
  intro k _ hm
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨ha,hb⟩ := p.s.bounds P h₀ g h (p.a.cut P g h z) k
  have hw : (p.s.stage 0).base ≤ p.bins.base := by
    change 2^(4*p.s.r+1) ≤ 2^(2*p.bins.t)
    rw [p.eqt]
    exact Nat.pow_le_pow_right (by decide) (by have := p.s.large_t; omega)
  have he := of_decide_eq_true hy
  have ha' : p.X P g h z k < p.bins.base := Nat.lt_of_lt_of_le ha hw
  have hb' : p.Y P g h z k < p.bins.base := Nat.lt_of_lt_of_le hb hw
  rw [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] at he
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hx).1,decide_eq_true he⟩

def lmem (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.bins.store (p.mask P true h g) (p.X P g h z)
def rmem (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.bins.store (p.mask P false g h) (p.Y P g h z)
def seed (p : Grid) (P : Prefixes) (g h z : Nat) :=
  p.bins.choose (p.mask P true h g) (p.mask P false g h) (p.X P g h z) (p.Y P g h z)

theorem run {p : Grid} (hsize : p.balanced) {P : Prefixes} {g h z : Nat} {a b : Mem}
    (hp : p.a.b.Monotone P) (hg : g ≤ h) (hl : p.lost P g h = false) (hz : z < 4)
    (ha : Agrees p.bins.size a (p.lmem P g h z)) (hb : Agrees p.bins.size b (p.rmem P g h z))
    (f : Vec) :
    let v := p.bins.run a b (p.seed P g h z) f
    v.time ≤ 120000000*p.B ∧
      ∀ k < p.D, p.common P g h z k → f k ≤ f v.val := by
  obtain ⟨ht,he⟩ := Meet.Bundle.run_ok (few hsize hg hl true) (few hsize hg hl false)
    (common_size hp hl hz) ha hb f
  rw [p.eqB] at ht
  exact ⟨ht,fun _ hk => he _ (Nat.lt_of_lt_of_le hk (Nat.le_trans p.contained p.sp))⟩

end Grid

end RangeMode.Twin
