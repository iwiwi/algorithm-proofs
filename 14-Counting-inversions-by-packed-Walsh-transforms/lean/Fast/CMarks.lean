module

public import Fast.CSelector

@[expose] public section
namespace Fast.Cascade
open Mat

open Letters

abbrev Slots (l q : ℕ) := Option (Slot l q)
abbrev Fields (I Y : Type) (l q : ℕ) := Y × (Slots l q → Axis I)

variable {l q : ℕ} {F I Y : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype Y] [DecidableEq Y]

def marks (s : Finset (Fin l)) (v : Label l q) : Slots l q → Bool
  | none => false
  | some (i,x) => decide (i ∈ s ∧ x = v i)

def piece (F I Y : Type) [Field F] [Fintype I] [DecidableEq I] [DecidableEq Y]
    (i : Fin l) (x : Fin q) :=
  idm F Y ⊠ oneAxis (some (i,x)) (axisH F I)

def sections (F I Y : Type) [Field F] [Fintype I] [DecidableEq I] [DecidableEq Y]
    (s : Finset (Fin l)) (v : Label l q) :=
  idm F Y ⊠ partH (marks s v) (axisH F I)

theorem piece_square (h2 : (2:F) ≠ 0) (i : Fin l) (x : Fin q) :
    piece F I Y i x ⊚ piece F I Y i x = idm F _ := by
  rw [piece,mul_kron,id_mul,oneAxis,tensor_mul,← kron_id F Y (Slots l q → Axis I)]
  congr 1
  conv_rhs => rw [← tensor_id]
  congr 1
  funext j
  split <;> simp [axis_square h2]

theorem piece_comm (i : Fin l) (x y : Fin q) :
    piece F I Y i x ⊚ piece F I Y i y = piece F I Y i y ⊚ piece F I Y i x := by
  rw [piece,piece,mul_kron,mul_kron]
  congr 1
  rw [oneAxis,oneAxis,tensor_mul,tensor_mul]
  congr 1
  funext j
  split_ifs <;> simp

theorem section_comm (s : Finset (Fin l)) (v : Label l q) (i : Fin l) (x : Fin q) :
    piece F I Y i x ⊚ sections F I Y s v = sections F I Y s v ⊚ piece F I Y i x := by
  rw [piece,sections,mul_kron,mul_kron]
  congr 1
  rw [oneAxis,partH,tensor_mul,tensor_mul]
  congr 1
  funext j
  split_ifs <;> simp

omit [Fintype Y] in
theorem section_empty (v : Label l q) :
    sections F I Y ∅ v = idm F _ := by
  rw [sections,← kron_id,partH]
  congr 1
  conv_rhs => rw [← tensor_id]
  congr 1
  funext j
  rcases j with _|⟨i,a⟩ <;> simp [marks]

theorem section_step {s : Finset (Fin l)} (v : Label l q) {i : Fin l} (hi : i ∉ s) :
    sections F I Y (insert i s) v = piece F I Y i (v i) ⊚ sections F I Y s v := by
  rw [sections,piece,sections,mul_kron,id_mul,partH,partH,oneAxis,tensor_mul]
  congr 2
  funext j
  rcases j with _|⟨j,a⟩
  · simp [marks]
  by_cases e : i=j
  · subst j
    simp [marks,hi,eq_comm (a:=v i)]
  simp [marks,e,Ne.symm e]

omit [Fintype Y] in
theorem section_blend (i : Fin l) (a : Fin q → F) :
    blend a (piece F I Y i) =
      idm F Y ⊠ wave I (fun k : Slots l q =>
        k.elim 0 (fun t => if t.1=i then a t.2 else 0)) := by
  funext x y
  simp [blend,piece,kron,wave,Fintype.sum_option,Fintype.sum_prod_type,
    Finset.mul_sum,mul_left_comm,ite_mul]

end Fast.Cascade
