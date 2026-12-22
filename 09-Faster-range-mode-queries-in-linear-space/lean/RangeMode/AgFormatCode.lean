module

public import RangeMode.AgSiftCodec

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Digits

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {x : I → List Nat} {j : I → Nat}

theorem Codec.encoding (h : Codec e a p) (hx : RandomList e x)
    (hl : ∀ i, (x i).length≤(p i).a) :
    Eval e (fun i => (p i).code (x i)) (fun i => (a i).Z^3) := by
  have hi : Access e (fun i => (p i).t+1) (fun i => (p i).top (x i)) (fun _ => 0) :=
    ⟨fun hf hk _ => ((hx.pull hf).default hk (h.n.pull hf)).div (h.base.pull hf)⟩
  have lo : Access e (fun i => (p i).a) (fun i => (p i).rest (x i)) (fun _ => 0) :=
    ⟨fun hf hk _ => ((hx.pull hf).default hk (h.n.pull hf)).mod (h.base.pull hf)⟩
  have hw := h.nat (x:=fun i => 2*(p i).t+1) (fun i =>
    Nat.le_trans (Nat.succ_le_succ (h.twice i))
      (Nat.le_trans (depth_cost _) (powerN _ (by decide))))
  have hp := h.nat (x:=fun i => 2^(2*(p i).t))
    (fun i => Nat.pow_le_pow_right (by decide) (h.twice i))
  have hb := (chunk_general h.room h.span h.doubled hw hp (h.logWord h.twice) hi).mono
    (s:=fun i => (a i).Z^3) (fun i => Nat.le_trans (steps_le (Nat.mul_le_mul_left _
      (h.fit i)) (Nat.mul_le_mul_left _ (h.fit i))) (bitCost (a i)))
  have hd := (lo.pack h.room h.slots h.base (fun i _ _ => Nat.mod_lt _ (p i).hb)
    (h.sizeWord.le (fun _ => low_size _))).mono (s:=fun i => (a i).Z^3) (fun i => by
      simp only [steps,Nat.zero_add,Nat.mul_one]
      exact Nat.le_trans (p i).slots (Nat.le_trans (h.fit i) (Nat.le_trans (a i).tiny
        (by simpa using (a i).power (by decide : 1≤3)))))
  have hh := (hx.1.eval _).pair hb (h.masks.eval _) (h.sizeWord.le (fun i =>
    Nat.le_trans (Nat.le_of_lt (pair_lt (Nat.lt_succ_of_le (hl i)) ((p i).bits_lt (x i))))
      (mask_size _)))
  exact hh.pair hd (h.low.eval _) (h.sizeWord.le
    (fun i => Nat.le_of_lt (Format.code_lt (hl i))))

theorem chunks_bound {a n : Nat} (ha : 0<a) :
    (n+a-1)/a≤n := (ceilBlock ha ..).mpr (Nat.le_mul_of_pos_right n ha)

theorem chunks_step {a n : Nat} (ha : 0<a) (hn : 0<n) :
    (n+a-1)/a=((n-a)+a-1)/a+1 := by
  by_cases hx : n≤a
  · have he := (ceilBlock ha n 1).mpr (by simpa using hx)
    have hl : 0<(n+a-1)/a := Nat.div_pos (by omega) ha
    have hv := Nat.eq_zero_of_le_zero (Nat.le_trans (chunks_bound (n:=n-a) ha)
      (Nat.le_of_eq (Nat.sub_eq_zero_of_le hx)))
    rw [hv]; omega
  rw [show n+a-1=((n-a)+a-1)+a by omega,Nat.add_div_right _ ha]

theorem split_length (p : Format) {n : Nat} {xs : List Nat} (h : xs.length≤n) :
    (p.split n xs).length=(xs.length+p.a-1)/p.a := by
  induction n generalizing xs with
  | zero =>
    rw [Format.split,List.length_nil]
    exact (Nat.eq_zero_of_le_zero (Nat.le_trans (chunks_bound p.ha) h)).symm
  | succ n ih =>
    rw [Format.split]
    by_cases he : xs.isEmpty
    · rw [ite_eq_left he,List.length_nil]
      have hh : xs.length=0 := by simp [List.isEmpty_iff.mp he]
      exact (Nat.eq_zero_of_le_zero (Nat.le_trans (chunks_bound p.ha) (Nat.le_of_eq hh))).symm
    have ht : 0<xs.length := List.length_pos_iff.mpr (fun h => by simp [h] at he)
    have hd : (xs.drop p.a).length≤n := by rw [List.length_drop]; have := p.ha; omega
    rw [ite_eq_right he,List.length_cons,ih hd,List.length_drop,chunks_step p.ha ht]

theorem split_cell (p : Format) {n i : Nat} {xs : List Nat} (hi : i<(p.split n xs).length) :
    nth (p.split n xs) i=p.code ((xs.drop (i*p.a)).take p.a) := by
  induction n generalizing i xs with
  | zero => simp [Format.split] at hi
  | succ n ih =>
    rw [Format.split] at hi ⊢
    split at hi
    · simp at hi
    rename_i he
    rw [ite_eq_right he]
    cases i with
    | zero => simp [nth]
    | succ i =>
      rw [Nat.succ_mul,Nat.add_comm (i*p.a),← List.drop_drop]
      exact ih (Nat.lt_of_succ_lt_succ hi)

end RangeMode.AG
