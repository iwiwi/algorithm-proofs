module

public import Convolution.Chunks.Small
public import Convolution.Chunks.Large
public import Convolution.Wide.Witness

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC
namespace Chunks

theorem scans (x : Input) : 2^x.n * (x.b+1) ≤ charge x := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (linear_cost _) (cube_peak _)

def choose : Work Input.n Input.data (fun x => low x.n x.b) charge :=
  (Wide.test 3).weaken fun x => Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (scans x)

def program : Act Input.n (fun x => pace x.n) Input.raw
    (fun x => encode x.n x.solve) charge :=
  (((Wide.scanTables.weaken scans).thenDo choose.keep).act _).thenDo (Act.test source.solve large)

def budget (n b : Nat) := factor b * (peakRate n+1)

theorem bud_pos (n b : Nat) : 0 < budget n b := Nat.mul_pos (factor_pos _) (Nat.succ_pos _)

theorem io (n b : Nat) : 2^n * (n+b+2) ≤ (n+2) * budget n b := by
  have h := Nat.le_trans (Wide.io_width n b) (Nat.mul_le_mul_left _ (linear_cost _))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (cube_peak n) (Nat.le_succ _)) h)
  exact Nat.le_of_eq (by unfold budget; rw [Nat.mul_comm, Nat.mul_assoc])

theorem realize :
    ∃ e, ∀ x : Input, ∃ t, Allowance (pace x.n) program.schedule x.memory (flat x.n x.solve) t ∧
      t + 2^x.n*(x.n+x.b+2) ≤ (x.n+2)^e * budget x.n x.b := by
  obtain ⟨d,h⟩ := program.realized
  let u (x : Input) := budget x.n x.b
  have w : Within Input.n (fun x => (x.n+2)^d * (charge x+1)) u := by
    refine ⟨d,fun x => Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1)⟩
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hw : Within Input.n (fun x => 2^x.n*(x.n+x.b+2)) u := by
    refine ⟨1,fun x => ?_⟩
    rw [Nat.pow_one]
    exact Nat.le_trans (io x.n x.b) (Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨e,g⟩ := (w.add hw).scale_positive (fun _ => bud_pos ..)
  refine ⟨e,fun x => ?_⟩
  obtain ⟨v,hv,hr⟩ := h x x.memory x.stored
  rw [show v = flat x.n x.solve from ints_exact hv] at hr
  exact ⟨_,hr,g x⟩

theorem translate (d : Nat) :
    ∃ e : Nat, ∀ n b a io, a+io ≤ (n+2)^d*budget n b →
      (pace n+1)*a+io ≤ (n+2)^e*(factor b*(rate n+1)) ∧
      32*a+io ≤ (n+2)^e*(factor b*(peakRate n+1)) := by
  refine ⟨d+5,?_⟩
  intro n b a io ha
  have hc : 32 ≤ (n+2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 5
  rw [Nat.pow_add]
  constructor
  · apply Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left io (Nat.succ_pos _)) _)
    rw [← Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    unfold budget
    rw [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_left_comm (pace n+1),
      Nat.mul_left_comm ((n+2)^5)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans (pace_upper n)
      (Nat.mul_le_mul (by omega) (Nat.le_succ _))))
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (by omega : 32*a+io ≤ 32*((n+2)^d*budget n b))
      (Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_of_eq (Nat.mul_comm ..)))

end Chunks

def blockAlgorithm : Schedule := Chunks.program.schedule

theorem block_raw :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (a : Nat),
      Convolution n f g h ∧
      Allowance (pace n) blockAlgorithm (arrays n b f g) (array h) a ∧
      a + 2^n * (n+b+2) ≤ (n+2)^e * Chunks.budget n b := by
  obtain ⟨e,he⟩ := Chunks.realize
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf hg fu gu
  obtain ⟨t,hr,hb⟩ := he x
  exact ⟨_,t,x.correct.lists,hr,hb⟩

end MSSC
