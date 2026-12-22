module

public import RangeMode.CrossStream

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid

def narrow (p : Grid) (m a : Mem) : Nat → Nat → Work Nat
  | 0,o => ⟨o,8⟩
  | r+1,o =>
    let l := p.across m a o r
    let h := p.across m a (o+2^r) r
    Work.charge (64+l.time+h.time)
      (p.narrow m a r (if l.val ≤ h.val then o else o+2^r))

def findSeed (p : Grid) (m a : Mem) := p.narrow m a p.s.N.log2 0
def seedTime (p : Grid) := 8+p.s.N.log2*(64+2*p.costGrid)

theorem narrow_time (p : Grid) (hf : p.Funded) (m a : Mem) (r o : Nat) :
    (p.narrow m a r o).time ≤ 8+r*(64+2*p.costGrid) := by
  induction r generalizing o with
  | zero => simp [narrow]
  | succ r ih =>
    have hh := p.across_time hf m a o r
    have hl := p.across_time hf m a (o+2^r) r
    dsimp only [narrow,Work.charge]
    rw [Nat.succ_mul]
    split
    · have := ih o; omega
    · have := ih (o+2^r); omega

theorem narrow_ok {p : Grid} {A : List Nat} {m a : Mem}
    (hm : Agrees p.cells m (p.memory A)) (ha : Agrees p.storeSize a (p.draft A)) (r o : Nat) :
    (p.narrow m a r o).val =
      bisect (p.s.world p.Q (p.s.rowsOf A) (p.s.target p.F A)) o r := by
  induction r generalizing o with
  | zero => rfl
  | succ r ih =>
    simp only [narrow,Work.charge,across_ok hm ha,bisect]
    split <;> exact ih _

theorem choose_seed {p : Grid} {A : List Nat} {m a : Mem} (hf : p.Funded)
    (hm : Agrees p.cells m (p.memory A)) (ha : Agrees p.storeSize a (p.draft A)) :
    (p.findSeed m a).val = p.seed A ∧ (p.findSeed m a).time ≤ p.seedTime :=
  ⟨narrow_ok hm ha _ _,narrow_time p hf m a _ _⟩

end Grid

namespace Spec

theorem scanWork (s : Spec) :
    s.costScan ≤ 20000*s.B*(s.w^5)*s.levels := by
  let v := s.w^3*s.levels
  have hu : 0 < s.w^3 := Nat.pow_pos s.hw
  have hl : 0 < s.levels := Nat.zero_lt_succ _
  have he : s.U = s.w^3 := by rw [Nat.pow_succ',Nat.pow_two]; rfl
  have hv : 0 < v := Nat.mul_pos hu hl
  have hs : s.singleTime ≤ 2000*v := by
    have hx : s.U+2 ≤ 3*s.w^3 := by omega
    have hy : 16+300*s.levels ≤ 316*s.levels := by omega
    have hz := Nat.mul_le_mul hx hy
    rw [Nat.mul_mul_mul_comm] at hz
    unfold v singleTime at *
    omega
  have hp : v ≤ s.w*v := Nat.le_mul_of_pos_left _ s.hw
  have hp' : s.w*v ≤ s.w*(s.w*v) := Nat.le_mul_of_pos_left _ s.hw
  have ha : 16+s.w*(16+s.singleTime) ≤ 2048*(s.w*v) := by
    have := Nat.mul_le_mul_left s.w (show 16+s.singleTime ≤ 2016*v by omega)
    rw [Nat.mul_left_comm] at this; omega
  have hb : 512+s.boxTime ≤ 3000*(s.w*(s.w*v)) := by
    have := Nat.mul_le_mul_left s.w (show 16+(16+s.w*(16+s.singleTime)) ≤ 2064*(s.w*v) by omega)
    rw [Nat.mul_left_comm] at this
    unfold boxTime; omega
  have hx := Nat.mul_le_mul_left s.span hb
  rw [span,← Nat.two_mul,Nat.mul_mul_mul_comm] at hx
  have hz : s.B*(s.w*(s.w*v)) > 0 := Nat.mul_pos s.hb (by omega)
  rw [costScan,span,← Nat.two_mul,show (5:Nat)=3+2 from rfl,Nat.pow_add,Nat.pow_two]
  have he' : 20000*s.B*(s.w^3*(s.w*s.w))*s.levels = 20000*(s.B*(s.w*(s.w*v))) := by
    unfold v; ac_rfl
  rw [he']; omega

end Spec

end RangeMode.Cross
