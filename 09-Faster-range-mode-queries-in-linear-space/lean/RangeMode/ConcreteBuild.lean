module

public import RangeMode.ConcreteRows
public import RangeMode.ConcreteOnline

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def build :=
  setup ;;ₘ positionProgram ;;ₘ samples ;;ₘ rows ;;ₘ set 0 (K 32 * R 0)

def prepareFactor := 1345*build.cost+1

theorem construct {A : List Nat} {g b L}
    (h : Linear.Scale A.length g b L)
    (hL : L = A.length.log2+1) (hg : g = Linear.grid L)
    (keys : ∀ x ∈ A, x < 2^(20*L)) :
    ∃ u v, u 0 = 32*A.length ∧ Index A g b L v ∧
      Exec (cap A.length) build (input [A.length]) (Positions.key A) u v (1345*(A.length*2^g)) := by
  obtain ⟨r,_,hr,er⟩ := setup_spec (m := Positions.key A) (r := input [A.length]) h hL hg rfl
  obtain ⟨a,b,ka,hb,eb⟩ := built_positions h hr keys (m := Positions.key A) (fun _ _ => rfl)
  obtain ⟨d,f,kd,hf,pf,ef⟩ := samples_spec h keys (hr.keep ka) hb
  have hd := hr.keep (ka.chain kd)
  obtain ⟨u,v,ku,hv,eu⟩ := rows_spec h hd hf pf
  have hu := (hd.keep ku).1
  have hn := h.hn
  have hl := h.wide
  have hs := Nat.le_mul_of_pos_left (2^g) hn
  have ht : 0 < 2^g := Nat.pow_pos (by decide)
  refine ⟨put u 0 (32*A.length),v,by simp [put],hv,
    (er.seq (eb.seq (ef.seq (eu.seq (assign ?_))))).le (by omega)⟩
  unfold cap; msimp <;> omega

theorem raw_small {A : List Nat} {w} (keys : ∀ x ∈ A, x < 2^w) :
    Small w (Positions.key A) := by
  intro i
  by_cases hi : i < A.length
  · rw [Positions.key_eq hi]
    exact keys _ (List.getElem_mem _)
  · simp [Positions.key,List.getElem?_eq_none (Nat.le_of_not_gt hi),Nat.pow_pos]

theorem prepare {A : List Nat} {g b L}
    (h : Linear.Scale A.length g b L)
    (hL : L = A.length.log2+1) (hg : g = Linear.grid L)
    (keys : ∀ x ∈ A, x < 2^width A.length) :
    ∃ t pre, Finishes build.program (width A.length) (startPre A) t pre ∧
      Within (cap A.length) build.program (width A.length) (startPre A) t ∧
      t ≤ prepareFactor*(A.length*2^g) ∧ pre.reg 0 = 32*A.length ∧
      Index A g b L pre.mem ∧ Valid (width A.length) pre := by
  have hb := cap_fits h.hn
  have hx : ∀ x ∈ [A.length], x < 2^width A.length := by
    intro x he
    simp at he
    unfold cap at hb
    omega
  obtain ⟨u,v,hu,hv,eu⟩ := construct h hL hg (by rw [hL]; exact keys)
  obtain ⟨t,a,fa,wa,ta,ra,ma,va⟩ :=
    eu.program (Nat.le_of_lt hb) (by simp) hx (raw_small keys)
  refine ⟨t,a,fa,wa,?_,ra.trans hu,by rw [ma]; exact hv,va⟩
  have hp : 0 < A.length*2^g := Nat.mul_pos h.hn (Nat.pow_pos (by decide))
  rw [prepareFactor,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm]
  omega

end RangeMode.Concrete
