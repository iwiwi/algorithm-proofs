module

public import RangeMode.ConcreteSetup
public import RangeMode.ConcreteQuery

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def query := setup ;;ₘ solve

def width (n : Nat) := RAM.words 20 n

theorem cap_fits {n : Nat} (_hn : 0 < n) : cap n < 2^width n := by
  have hs : n < 2^(n.log2+1) := Nat.lt_log2_self
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 128))
  rw [show 128 = 2^7 by decide,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold width RAM.words
  omega

theorem budget {n g b L : Nat} (h : Linear.Scale n g b L) :
    20*L + Linear.time g b L ≤ 24000*2^b := by
  have hl : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right L h.hl
  have h1 := h.log2_bound
  have h2 := h.cost
  omega

def queryFactor := 24000*query.cost+1

theorem query_exec {A : List Nat} {m : Tape} {g b L}
    (h : Linear.Scale A.length g b L)
    (hL : L = A.length.log2+1) (hg : g = Linear.grid L) (hm : Index A g b L m)
    {l z : Nat} (hl : l < z) (hz : z ≤ A.length) :
    ∃ u, Exact A l z (u 0) ∧
      Exec (cap A.length) query (input [A.length,l,z,32*A.length]) m u m (24000*2^b) := by
  obtain ⟨a,ka,ha,ea⟩ := setup_spec (m := m) (r := input [A.length,l,z,32*A.length]) h hL hg rfl
  obtain ⟨u,hu,eu⟩ := solve_spec h hm hl hz ha (ka.eq 1) (ka.eq 2)
  exact ⟨u,hu,(ea.seq eu).le (budget h)⟩

theorem online {A : List Nat} {g b L} {pre : State}
    (h : Linear.Scale A.length g b L)
    (hL : L = A.length.log2+1) (hg : g = Linear.grid L)
    (hm : Index A g b L pre.mem) (hs : pre.reg 0 = 32*A.length)
    (hv : Valid (width A.length) pre)
    {l z : Nat} (hl : l < z) (hz : z ≤ A.length) :
    ∃ t out, Finishes query.program (width A.length) (startQuery pre A.length l z) t out ∧
      Within (cap A.length) query.program (width A.length) (startQuery pre A.length l z) t ∧
      t^2*L ≤ 8*queryFactor^2*A.length ∧ Exact A l z (out.reg 0) ∧
      out.mem = retained pre (32*A.length) := by
  let m := retained pre (32*A.length)
  have hk : Keep (32*A.length) pre.mem m := fun _ hi => ite_eq_left hi
  have hb := cap_fits h.hn
  have hsmall : Small (width A.length) m := by
    intro j
    dsimp [m,retained]
    split
    · exact hv.2 j
    · exact Nat.zero_lt_of_lt hb
  have hx : ∀ x ∈ [A.length,l,z,32*A.length], x < 2^width A.length := by
    intro x he
    simp at he
    unfold cap at hb
    omega
  obtain ⟨u,hu,eu⟩ := query_exec h hL hg (index_stays h hm hk) hl hz
  obtain ⟨t,a,fa,wa,ta,ra,ma,_⟩ := eu.program (Nat.le_of_lt hb) (by simp) hx hsmall
  unfold startQuery
  rw [hs]
  refine ⟨t,a,fa,wa,?_,by rw [ra]; exact hu,ma⟩
  have hp : 0 < 2^b := Nat.pow_pos (by decide)
  have ht : t ≤ queryFactor * 2^b := by
    rw [queryFactor,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right L (Nat.pow_le_pow_left ht 2))
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm 8,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h.root.1

end RangeMode.Concrete
