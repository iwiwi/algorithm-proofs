module

public import RangeMode.LadderPalette

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Base

theorem growth (p : Base) (A : List Nat) {i j : Nat} (h : i ≤ j) :
    total p.d (score (p.matrix A) i j) ≤ (j-i)*p.B := by
  apply Nat.le_trans _ (Nat.le_trans (p.mass_bound A (slice A (i*p.B) (j*p.B))) (by
    rw [slice,List.length_take,Nat.sub_mul]; omega))
  exact total_le fun k _ => Nat.le_of_eq (p.actual A h k)

theorem extent (p : Base) (A : List Nat) : Jump.offset p.b.Q (p.matrix A) p.d ≤ A.length := by
  apply Nat.le_trans (p.mass_bound A (A.take (p.b.Q*p.B)))
  rw [List.length_take]; omega

theorem bounded (p : Base) (A : List Nat) (k i : Nat) : p.matrix A k i ≤ A.length := by
  unfold matrix Packed.entry
  cases (p.keys A)[k]? with
  | none => exact Nat.zero_le _
  | some x =>
    change (A.take _).count x ≤ _
    exact Nat.le_trans ((List.take_sublist _ _).count_le x) List.count_le_length

theorem rows {p : Base} {A : List Nat} (hn : A.length < p.b.Q*p.B) :
    Jump.MatrixRows p.d p.b.Q (p.matrix A) := by
  refine ⟨Nat.lt_of_lt_of_le p.dp p.dq,?_,?_,?_,?_⟩
  · intro k i j hij
    unfold matrix
    rw [entry_diff _ A _ (Nat.mul_le_mul_right p.B hij)]
    omega
  · intro k
    dsimp only [matrix,Packed.entry]; cases (p.keys A)[k]? <;> simp
  · intro k i hi
    have hl := Nat.le_trans (Nat.le_of_lt hn) (Nat.mul_le_mul_right p.B hi)
    rw [matrix,matrix,List.take_of_length_le hl,List.take_of_length_le (Nat.le_of_lt hn)]
  · intro k i hk
    have hu : (p.keys A)[k]? = none := List.getElem?_eq_none (Nat.le_trans (p.keys_len A) hk)
    simp only [matrix,Packed.entry,hu]

theorem in_mem {p : Base} {A : List Nat} {m : Mem} {pages : Nat} (hn : A.length < p.b.Q*p.B)
    (hp : pages*p.b.p.t*p.b.p.t = p.d*p.b.Q)
    (hm : Agrees (Jump.words A.length pages p.b.p.t) m
      (Jump.writeRows p.b.Q pages p.b.p.t (p.matrix A))) :
    Jump.get p.d p.b.Q pages p.b.p.t m = p.matrix A :=
  Jump.get_eq (rows hn) hp (p.extent A) hm

theorem votes {p : Base} {U : Nat} (hu : U ≤ p.d) (A : List Nat) {i j : Nat} (h : i ≤ j) :
    weight U (fun k => decide (0 < score (p.matrix A) i j k)) ≤ (j-i)*p.B := by
  have ha := weight_mono (fun k => decide (0 < score (p.matrix A) i j k)) hu
  apply Nat.le_trans ha
  apply Nat.le_trans _ (p.growth A h)
  apply total_le; intro k _
  simp only [bit,decide_eq_true_eq]; split <;> omega

theorem chosen {p : Base} {A : List Nat} {i j x U : Nat} (hij : i ≤ j)
    (hx : mass A p.B i j x = high A p.B i j) (hu : U ≤ p.d)
    (hbig : A.length < U*high A p.B i j) :
    ∃ k < U, (∀ a b, a ≤ b → score (p.matrix A) a b k = mass A p.B a b x) ∧
      score (p.matrix A) i j k = high A p.B i j ∧ Gate.Plan.Top (p.matrix A) p.b.Q i j k := by
  obtain ⟨k,hk,he,hf⟩ := covers hij hu (x := x) (by rw [hx]; exact hbig)
  rw [hx] at hf
  refine ⟨k,hk,he,hf,?_⟩
  intro r _
  rw [hf]
  exact Nat.le_trans (p.fits A hij r) (mass_top ..)

end Base

end RangeMode.Ladder
