module

public import Convolution.Cover.Greedy

@[expose] public section
set_option autoImplicit false

/-!
Every block covers all its rows, including in degenerate cases.
We charge all scheduled rounds even if a previous round has already
emptied the list.
-/

namespace MSSC.Block
variable (x : Block)

def advance (v : List Pair × List Mask) :=
  (x.missed v.1,x.pick v.1::v.2)

def schedule : Nat → List Pair × List Mask
  | 0 => (x.targets,[])
  | j+1 => x.advance (schedule j)

def family := (x.schedule x.copies).2
def waiting (j : Nat) := (x.schedule j).1
def left (j : Nat) := (x.waiting j).length

theorem left_next (j : Nat) : x.waiting (j+1) = x.missed (x.waiting j) := rfl

theorem waiting_initial (j : Nat) : (x.waiting j).Sublist x.targets := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih => exact List.Sublist.trans (List.filter_sublist ..) ih

theorem waiting_bound (j : Nat) : x.left j ≤ 2^(2*x.n) := by
  apply Nat.le_trans (x.waiting_initial j).length_le
  apply Nat.le_trans (List.length_filter_le ..)
  rw [length_rows,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem monotone (j : Nat) : x.left (j+1) ≤ x.left j := List.length_filter_le ..

theorem removed (j : Nat) :
    x.left j * x.freq ≤ (x.left j-x.left (j+1))*x.count :=
  x.pick_good _ (x.waiting_initial j).subset

theorem many_removed (i r : Nat) :
    x.left (i+r)*x.freq*r ≤ (x.left i-x.left (i+r))*x.count := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : x.left (i+r+1) ≤ x.left (i+r) := x.monotone (i+r)
    have hl : x.left (i+r) ≤ x.left i := by
      clear he ih
      induction r with
      | zero => exact Nat.le_refl _
      | succ j hh => exact Nat.le_trans (x.monotone _) hh
    rw [← Nat.add_assoc,Nat.mul_succ]
    apply Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ he)) ih) (Nat.le_trans (Nat.mul_le_mul_right _ he) (x.removed _)))
    rw [← Nat.add_mul,show x.left i - x.left (i+r) + (x.left (i+r) - x.left (i+r+1)) =
      x.left i - x.left (i+r+1) by omega]
    exact Nat.le_refl _

theorem halved (hf : 0 < x.freq) (i : Nat) : 2*x.left (i+x.period) ≤ x.left i := by
  have h₁ : x.count ≤ x.freq*x.period := by
    have he := Nat.div_add_mod x.count x.freq
    have hm := Nat.mod_lt x.count hf
    rw [period,Nat.mul_add,Nat.mul_one]
    omega
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left (x.left (i+x.period)) h₁)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc ..).symm) (x.many_removed i x.period))
  have := Nat.le_of_mul_le_mul_right h₂ (Nat.lt_of_lt_of_le hf x.freq_le)
  omega

theorem shrink (hf : 0 < x.freq) (r : Nat) : 2^r * x.left (r*x.period) ≤ x.left 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (x.halved hf _)) ih

theorem done (hf : 0 < x.freq) : x.waiting x.copies = [] := by
  have h : 2^(2*x.n+1)*x.left x.copies ≤ 2^(2*x.n) :=
    Nat.le_trans (x.shrink hf (2*x.n+1)) (x.waiting_bound 0)
  have hz : x.left x.copies = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    have he := Nat.le_trans (Nat.le_mul_of_pos_right _ hp) h
    rw [Nat.pow_succ] at he
    have := Nat.pow_pos (by decide : 0 < 2) (n := 2*x.n)
    omega
  exact List.eq_nil_of_length_eq_zero hz

theorem valid_mask (hf : 0 < x.freq) {D : Mask} (hD : D ∈ x.family) :
    D ∈ layer x.n x.d := by
  suffices h : ∀ j, D ∈ (x.schedule j).2 → D ∈ layer x.n x.d from h _ hD
  intro j
  induction j with
  | zero => simp [schedule]
  | succ j ih =>
    intro h
    rcases List.mem_cons.mp h with he|he
    · rw [he]; exact x.pick_mem hf _
    · exact ih he

theorem family_length : x.family.length = x.copies := by
  suffices h : ∀ j, (x.schedule j).2.length = j from h _
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [schedule,advance,List.length_cons,ih]

theorem dispatch (hf : 0 < x.freq) {r : Pair} (hr : r ∈ x.targets) :
    ∃ D ∈ x.family, x.accepts D r := by
  have h (j : Nat) : r ∈ x.waiting j ∨ ∃ D ∈ (x.schedule j).2, x.accepts D r := by
    induction j with
    | zero => exact .inl hr
    | succ j ih =>
      rcases ih with hu|⟨D,hD,he⟩
      · by_cases hv : x.accepts (x.pick (x.waiting j)) r
        · exact .inr ⟨_,List.mem_cons_self ..,hv⟩
        · exact .inl (List.mem_filter.mpr ⟨hu,by change (!x.accepts (x.pick (x.waiting j)) r) = true; simp [hv]⟩)
      · exact .inr ⟨D,List.mem_cons_of_mem _ hD,he⟩
  exact (h x.copies).resolve_left (by rw [x.done hf]; simp)

theorem copies_bound : x.copies*x.freq ≤ (2*x.n+1)*2*x.count := by
  have h := Nat.div_mul_le_self x.count x.freq
  rw [copies,Nat.mul_assoc,period,Nat.add_mul (x.count/x.freq),Nat.one_mul,Nat.mul_assoc _ 2 x.count]
  exact Nat.mul_le_mul_left _ (by have := x.freq_le; omega)

end MSSC.Block
