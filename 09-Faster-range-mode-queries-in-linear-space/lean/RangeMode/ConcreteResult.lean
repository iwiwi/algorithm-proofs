module

public import RangeMode.ConcreteCode

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem prepare_rate {n g b L t} (h : Linear.Scale n g b L)
    (ht : t ≤ prepareFactor*(n*2^g)) :
    t^2 ≤ 2*833901^2*n^3*L := by
  have he : prepareFactor = 833901 := by rw [prepareFactor,build_code.1]
  rw [he] at ht
  apply Nat.le_trans (Nat.pow_le_pow_left ht 2)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left (833901^2) (Nat.mul_le_mul_left (n^2) h.root.2))
  rw [show n^3 = n^2*n from Nat.pow_succ n 2]
  exact Nat.le_of_eq (by ac_rfl)

/-- The finite RAM benchmark in the same static online interface as Solves.
    All steps through HALT are counted. The build is also bounded in time
    and every run is bounded in memory addresses. -/
def Benchmark (p q : Program) : Prop :=
  ∀ (A : List Nat), 0 < A.length → (∀ x ∈ A, x < 2^RAM.words 20 A.length) →
    ∃ t pre,
      Finishes p (RAM.words 20 A.length) (startPre A) t pre ∧
      Within (128*A.length) p (RAM.words 20 A.length) (startPre A) t ∧
      t^2 ≤ 2*833901^2*A.length^3*(A.length.log2+1) ∧
      pre.reg 0 = 32*A.length ∧ pre.reg 0+1 ≤ 33*A.length ∧
      ∀ l z, l < z → z ≤ A.length →
        ∃ k out, Finishes q (RAM.words 20 A.length) (startQuery pre A.length l z) k out ∧
          Within (128*A.length) q (RAM.words 20 A.length) (startQuery pre A.length l z) k ∧
          k^2*(A.length.log2+1) ≤ 8*13560001^2*A.length ∧
          Exact A l z (out.reg 0) ∧ out.mem = retained pre (32*A.length)

theorem benchmark : Benchmark build.program query.program := by
  intro A hn keys
  have h := Linear.choose_scale hn
  obtain ⟨t,a,fa,wa,ta,ra,ma,va⟩ := prepare h rfl rfl keys
  refine ⟨t,a,fa,wa,prepare_rate h ta,ra,by omega,?_⟩
  intro l z hl hz
  obtain ⟨k,u,fu,wu,tu,eu,mu⟩ := online h rfl rfl ma ra va hl hz
  have he : queryFactor = 13560001 := by rw [queryFactor,query_code.1]
  rw [he] at tu
  exact ⟨k,u,fu,wu,tu,eu,mu⟩

end RangeMode.Concrete
