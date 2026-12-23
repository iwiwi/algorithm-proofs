module

public import Convolution.Ultra.Additive

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Direct program for the wide regime, including the common least
witness wrapper. The same program works for every qualifying header. -/

namespace MSSC.Ultra

open Wide Witness

def gate : Work Input.n Input.raw (fun p => decide (threshold p.n ≤ p.b))
    (fun p => p.b+1) := by
  have h : Param Input.n Input.raw Input.n := ⟨(Fast.id _).fst,Poly.base _⟩
  have u := (h.mul h).add ((Param.const _ 3).mul h)
  exact Wide.compare u.pow2 (Fast.id _).snd.fst

theorem gate_correct :
    ∃ e, ∀ (n b : Nat) (f g : List Int), BlockFits n b f → BlockFits n b g →
    Time gate.program (arrays n b f g) (.flag (decide (threshold n ≤ b)))
      ((n+2)^e*((b+1)+1)) := by
  obtain ⟨e,he⟩ := gate.realized
  refine ⟨e,?_⟩
  intro n b f g hf hg
  obtain ⟨p,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf.1 hg.1 hf.2 hg.2
  obtain ⟨_,hv,hr⟩ := he p p.memory p.stored
  rw [fits_bool.mp hv] at hr
  exact hr

theorem exact :
    ∃ e, ∀ (n b : Nat) (f g : List Int), threshold n ≤ b+1 →
      BlockFits n b f → BlockFits n b g →
    ∃ h : List Int, Convolution n f g h ∧
      Time program.program (arrays n b f g) (array h) ((n+2)^e*(scanBudget n b+1)) := by
  obtain ⟨e,he⟩ := tall
  refine ⟨e,?_⟩
  intro n b f g big hf hg
  obtain ⟨p,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf.1 hg.1 hf.2 hg.2
  obtain ⟨_,hv,hr⟩ := he p big p.memory p.stored
  rw [ints_exact hv] at hr
  exact ⟨_,p.correct.lists,hr⟩

def packed : Program := .seq
  (.seq Wide.prepare.program (.pair (.atom .fst) program.program)) Wide.recover.program

theorem spending (a c d : Nat) :
    ∃ e, ∀ n b : Nat,
    ((n+2)^a*(scanBudget n b+1) + (2+(n+2)^c*(scanBudget n (n+b)+1)+1) + 1 +
      (n+2)^d*(scanBudget n b+1) + 1) ≤ (n+2)^e*((b+1)*2^n) := by
  have v := (Poly.base (fun n : Nat => n)).add (.const 2)
  have k := ((v.pow a).mul (.const 2)).add
    (((Poly.const 2).add ((v.pow c).mul v)).add (.const 1))
  obtain ⟨e,he⟩ := ((k.add (.const 1)).add ((v.pow d).mul (.const 2))).add (.const 1)
  refine ⟨e,?_⟩
  intro n b
  let B := (b+1)*2^n
  have hp : 0 < B := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have g : scanBudget n b+1 ≤ 2*B := by
    unfold scanBudget
    rw [Nat.mul_comm]
    change B+1 ≤ 2*B
    omega
  have u : scanBudget n (n+b)+1 ≤ (n+2)*B := by
    have a := Nat.mul_le_mul_right (2^n) (Heavy.packed_length n b)
    unfold scanBudget
    rw [Nat.mul_comm,show n+2=n+1+1 from rfl,Nat.succ_mul (n+1) B]
    rw [Nat.mul_assoc] at a
    exact Nat.add_le_add a hp
  apply Nat.le_trans _ (Nat.mul_le_mul_right B (he n))
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  simp only [Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ g) (Nat.add_le_add (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ hp) (Nat.mul_le_mul_left _ u)) hp)) hp)
    (Nat.mul_le_mul_left _ g)) hp

theorem packed_correct :
    ∃ e, ∀ (n b : Nat) (f g : List Int), threshold n ≤ b →
      BlockFits n b f → BlockFits n b g →
    ∃ (h w : List Int) (a : Nat), Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time packed (arrays n b f g) (.pair (array h) (array w)) a ∧
      a ≤ (n+2)^e*((b+1)*2^n) := by
  obtain ⟨a,ha⟩ := Wide.starts
  obtain ⟨c,hc⟩ := exact
  obtain ⟨d,hd⟩ := Wide.finishes
  obtain ⟨e,he⟩ := spending a c d
  refine ⟨e,?_⟩
  intro n b f g big hf hg
  have hf' := left_fits hf
  have hg' := right_fits hg
  obtain ⟨z,hz,hm⟩ := hc n (n+b) _ _ (by omega) hf' hg'
  obtain ⟨hval,hidx⟩ := decode hf.1 hg.1 hz
  have hr := ha n b f g hf hg
  have hs := hd n b z (hz.fits hf' hg')
  have hn : Time (.atom .fst) (arrays n (n+b) (left n f) (right n g)) (.num n) 2 :=
    .atom .fst (Nat.le_refl _)
  have hq := Run.pair hn hm (Nat.le_refl _)
  have h := Run.seq (Run.seq hr hq (Nat.le_refl _)) hs (Nat.le_refl _)
  exact ⟨_,_,_,hval,hidx,h,he n b⟩

end MSSC.Ultra
