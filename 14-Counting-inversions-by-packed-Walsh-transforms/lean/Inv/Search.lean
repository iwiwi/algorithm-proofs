module

public import Inv.Outer

@[expose] public section
namespace Inv.RAM
open E

/-- Start at 1 and increase the scratch cell exactly while the current value
is below the target. The bound includes the iterations after the last update. -/
def scratch : E := read 10 0

def search (n stop : E) : Code :=
  .store 10 0 1 ▷ .repeat 7 n (.branch stop .skip (.store 10 0 (scratch + 1)))

variable {q : Scale} {r : Tape} {m u : Heap} {x k z : Nat}

theorem evalScratch (hm : m 10 0 = x) (hx : x ≤ q.N) :
    Eval q.w q.s r m scratch x := Eval.zero.load (Scale.cell0 q) hm (q.small hx)

theorem runSearch {n stop : E} (hk : 0 < k) (hx : x ≤ q.N) (hkx : k ≤ x+1)
    (en : Eval q.w q.s r (wr m 10 0 1) n x) (ec : n.cost = 1) (sc : stop.cost ≤ 18)
    (test : ∀ (i : Nat) (v : Heap) (l : Nat), 1 ≤ l → l ≤ k → v 10 0 = l →
      Eval q.w q.s (put r 7 i) v stop (if l < k then 0 else 1)) :
    ∃ u, Run q.w q.s (search n stop) r m u (40*q.N) ∧ u 0 = m 0 ∧ u 10 0 = k := by
  let P := fun (i : Nat) (u : Heap) => u 0 = m 0 ∧ u 10 0 = min (i+1) k
  have h0 : P 0 (wr m 10 0 1) := by simp +decide [P,Nat.min_eq_left hk]
  have step : ∀ i, i < x → ∀ v, P i v →
      ∃ u, Run q.w q.s (.branch stop .skip (.store 10 0 (scratch + 1)))
        (put r 7 i) v u 26 ∧ P (i+1) u := by
    intro i hi v hv
    obtain ⟨hi',hv⟩ := hv
    have et := test i v (min (i+1) k) (by omega) (by omega) hv
    by_cases h : min (i+1) k < k
    · rw [ite_eq_left h] at et
      have es : Eval q.w q.s (put r 7 i) v scratch (min (i+1) k) :=
        evalScratch hv (by omega)
      have enext := es.add (.one (q:=q)) (q.linear (by omega))
      refine ⟨_, (Run.no et (.store .zero (Scale.cell0 q) enext)).more ?_,?_,?_⟩
      · change stop.cost + 6 + 1 ≤ _; omega
      · simp +decide [hi']
      · simp; omega
    · rw [ite_eq_right h] at et
      exact ⟨v,(Run.yes et (by decide) .skip).more (by omega),hi',by omega⟩
  obtain ⟨u,hu,hi,hf⟩ := Run.loopState (i:=7) (t:=3+28*x) P 26 en h0 step
    (by rw [ec]; omega)
  rw [Nat.min_eq_right hkx] at hf
  refine ⟨u,(Run.seq (.store .zero (Scale.cell0 q) (.one (q:=q))) hu).more ?_,hi,hf⟩
  change 3 + (3 + 28*x) + 1 ≤ _
  have := q.npos
  omega

def findK := search (reg 0) (less (reg 0) (pow2 scratch))
def findL := search (reg 1) (less (reg 1 + 3) ((scratch + 2) * (scratch + 2)))

theorem runFindK {n : Nat} (rn : r 0 = n) (m : Heap) (hq : q = scale n) :
    ∃ u, Run q.w q.s findK r m u (40*q.N) ∧ u 0 = m 0 ∧ u 10 0 = q.K := by
  have h : q.K = n.log2+1 := by rw [hq]; rfl
  have hx : n < q.N := by rw [hq]; exact Scale.nlt _
  refine runSearch q.pos (Nat.le_of_lt hx) (by rw [h]; have := Nat.log2_le_self n; omega)
    (.regEq rn (q.small (by omega))) rfl (by decide) ?_
  intro i v l hl hu hv
  have en : Eval q.w q.s (put r 7 i) v (reg 0) n :=
    .regEq (by simp +decide [rn]) (q.small (by omega))
  have es := (evalScratch (r:=put r 7 i) hv (Nat.le_trans hu (Nat.le_of_lt q.kn))).pow (q.shift hu)
  have iff : l < q.K ↔ 2^l ≤ n := by
    by_cases h0 : n = 0
    · have : 0 < 2^l := Nat.pow_pos (by decide)
      rw [h0,Nat.log2_zero] at h
      omega
    rw [h,← Nat.le_log2 h0]
    omega
  by_cases h1 : l < q.K
  · rw [ite_eq_left h1]; exact en.ge es (iff.mp h1)
  · rw [ite_eq_right h1]; exact en.lt es (by omega)

theorem runFindL (rk : r 1 = q.K) (m : Heap) :
    ∃ u, Run q.w q.s findL r m u (40*q.N) ∧ u 0 = m 0 ∧ u 10 0 = q.L := by
  have h := q.lle
  have k := q.kn
  refine runSearch q.lpos (Nat.le_of_lt k) (by omega)
    (.regEq rk (q.small (by omega))) rfl (by decide) ?_
  intro i v l _ hu hv
  have ek : Eval q.w q.s (put r 7 i) v (reg 1) q.K :=
    .regEq (by simp +decide [rk]) (q.small (by omega))
  have et := ek.add (Eval.const (q:=q) (k:=3) (by decide)) (q.linear (by omega))
  have es : Eval q.w q.s (put r 7 i) v (scratch + 2) (l+2) :=
    (evalScratch hv (by omega)).add (.two (q:=q)) (q.linear (by omega))
  have ep := es.mul es (q.prod (by omega) (by omega))
  by_cases h1 : l < q.L
  · rw [ite_eq_left h1]
    exact et.ge ep (Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) q.good)
  · rw [ite_eq_right h1]
    exact et.lt ep (Nat.lt_of_lt_of_le q.stop (Nat.mul_le_mul (by omega) (by omega)))

end Inv.RAM
