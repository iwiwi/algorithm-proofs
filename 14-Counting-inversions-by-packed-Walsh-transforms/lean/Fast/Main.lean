module

public import Inv.Vector
public import Fast.GReturn
public import Fast.Loss

@[expose] public section
namespace Inv.RAM

/-- One uniform program for strict inversion counting on permutations.
The quartic inequality avoids real-valued rounding conventions. The
logarithms are binary and the machine cost includes all preprocessing. -/
theorem exact_inversion_bound :
    ∃ p : Code, ∀ xs : List Nat, xs.Perm (List.range xs.length) →
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  refine ⟨Fast.Tab.program,?_⟩
  intro xs hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : a.s ≤ 32*(xs.length+1) := by unfold Scale.s; omega
  obtain ⟨v,hv,ev⟩ := Fast.Tab.program_run (a:=a) rfl hp
  exact ⟨hs,a.addrspace,v,_,hv,ev,Fast.Tab.time _⟩

/-- The same guarantee for arbitrary unsigned input words, including ties.
The machine constructs stable ranks and pays for this conversion. -/
theorem exact_word_inversion_bound :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  refine ⟨Fast.Tab.onWords,?_⟩
  intro xs
  dsimp only
  intro hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : a.s ≤ 32*(xs.length+1) := by unfold Scale.s; omega
  obtain ⟨v,hv,ev⟩ := Fast.Tab.onWords_run (a:=a) rfl hp
  exact ⟨hs,a.addrspace,v,_,hv,ev,Fast.Tab.wordTime _⟩

/-- The deterministic interpreter computes the specified output and charges
at most the time budget of the checked run. -/
theorem exact_inversion_execute {xs : List Nat} (hp : xs.Perm (List.range xs.length)) :
    let n := xs.length
    let K := n.log2 + 1
    let H := K.log2 + 1
    let result := execute Fast.Tab.program (init n) (start xs)
    result.1 1 0 = inversions xs ∧
    result.2^4 * H ≤ (n+1)^4 * K^2 * 2^(min (512*(H.log2.sqrt+1)) (2097152*(H.log2.log2+1)^2)) := by
  obtain ⟨v,hv,ev⟩ := Fast.Tab.program_run (a:=scale xs.length) rfl hp
  have ⟨he,ht⟩ := hv.sound
  exact ⟨by rw [he,ev],(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)).trans (Fast.Tab.time _)⟩

/-- Eliminating quotient and remainder. The fixed multiplier c covers the
expansion of the finite code. The inputs occupy the low eighth of each
wider word and the machine uses three times the bank capacity. -/
theorem division_free_inversion_bound :
    ∃ (p : Code) (c : Nat), p.plain ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 48 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 96*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  open Fast.Arith in
    refine ⟨compile Fast.Tab.onWords,(factorOf Fast.Tab.onWords)^4,compile_plain _,?_⟩
  intro xs
  dsimp only
  intro hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : Fast.Arith.cells a ≤ 96*(xs.length+1) := by unfold Fast.Arith.cells Scale.s; omega
  have hc := Fast.Arith.cells_fit a
  have ht := Fast.Arith.reduced_run a rfl hp
  rw [Fast.Arith.cells_eq] at hs hc ht
  rw [Fast.Arith.width_eq] at hc ht
  exact ⟨hs,hc,ht⟩

/-- The same time order without multiplication, division, remainder or
bitwise Boolean operations. The source keys are unchanged. The code uses
only addition, truncated subtraction, comparison, shifts and memory. -/
theorem multiplication_free_inversion_bound :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  open Fast.Shift in
    refine ⟨restricted Fast.Tab.onWords,overhead Fast.Tab.onWords,program_addShift _,?_⟩
  intro xs
  dsimp only
  intro hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : Fast.Shift.capacity a ≤ 128*(xs.length+1) := by unfold Fast.Shift.capacity; omega
  have hc := Fast.Shift.fits_address a
  have ht := Fast.Shift.program_run a rfl hp
  rw [Fast.Arith.width_eq] at hc ht
  exact ⟨hs,hc,ht⟩

/-- The full inversion vector in the same time. Cell i of bank nine
receives the number of earlier keys strictly larger than key i. -/
theorem exact_word_inversion_vector :
    ∃ p : Code, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 16 * (K + 1)
      let s := 16 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 w) →
      s ≤ 32*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ Nat.pow (n+1) 4 * Nat.pow K 2 * Nat.pow 2 J := by
  refine ⟨Fast.Vec.onWords,?_⟩
  intro xs
  dsimp only
  intro hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : a.s ≤ 32*(xs.length+1) := by unfold Scale.s; omega
  obtain ⟨v,hv,ev⟩ := Fast.Vec.onWords_run (a:=a) rfl hp
  refine ⟨hs,a.addrspace,v,_,hv,ev.scalar,?_,Fast.Vec.time _⟩
  intro i hi
  exact (ev.entries i hi).trans (Fast.Vec.atScale_one _ _ hi.le)

/-- All entries and the total using addition, truncated subtraction,
comparison, shifts and memory access. Ties contribute zero. -/
theorem multiplication_free_inversion_vector :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 64 * Nat.pow 2 K
      (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      s ≤ 128*(n+1) ∧ 32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        (∀ i, i < n → out 9 i = inversionsEndingAt xs i) ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  open Fast.Shift in
    refine ⟨restricted Fast.Vec.onWords,overhead Fast.Vec.onWords,program_addShift _,?_⟩
  intro xs
  dsimp only
  intro hp
  let a := scale xs.length
  have hn : a.N ≤ 2*(xs.length+1) := Scale.nbound xs.length
  have hs : Fast.Shift.capacity a ≤ 128*(xs.length+1) := by unfold Fast.Shift.capacity; omega
  have hc := Fast.Shift.fits_address a
  obtain ⟨v,t,hv,ev,ht⟩ := Fast.Vec.limited (a:=a) rfl hp
  rw [Fast.Arith.width_eq] at hc hv
  refine ⟨hs,hc,v,t,hv,ev.scalar,?_,ht⟩
  intro i hi
  exact (ev.entries i hi).trans (Fast.Vec.atScale_one _ _ hi.le)

/-- All closed rectangle counts with multiplicity. The inputs are points
and pairs of opposite corners. Queries are answered in order in bank five.
The program uses addition, truncated subtraction, shifts and comparisons. -/
theorem offline_rectangle_bound :
    ∃ (p : Code) (c : Nat), p.addShift ∧ ∀ (ps : List Point) (qs : List Rectangle),
      let n := ps.length + qs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let J := min (512*(H.log2.sqrt+1)) (2097152*Nat.pow (H.log2.log2+1) 2)
      let w := 128 * (K + 1)
      let s := 256 * (n + 1)
      let U := Nat.pow 2 (16 * (K+1))
      (∀ p ∈ ps, p.1 < U ∧ p.2 < U) →
      (∀ q ∈ qs, (q.1.1 < U ∧ q.1.2 < U) ∧ (q.2.1 < U ∧ q.2.2 < U) ∧
        q.1.1 ≤ q.2.1 ∧ q.1.2 ≤ q.2.2) →
      32*s ≤ Nat.pow 2 w ∧
      ∃ out t, Run w s p (init n) (planeStart ps qs) out t ∧
        (∀ i, ∀ h : i < qs.length, out 5 i = inRectangle ps qs[i]) ∧
        Nat.pow t 4 * H ≤ c * (Nat.pow (n+1) 4 * Nat.pow K 2 *
          Nat.pow 2 J) := by
  refine ⟨Fast.Geo.program,Nat.pow Fast.Geo.factor 4,Fast.Geo.add_shift,?_⟩
  intro ps qs
  dsimp only
  intro h h'
  have hv : Fast.Geo.Valid ps qs := ⟨h,h'⟩
  obtain ⟨v,rv,ev⟩ := Fast.Geo.completed hv
  have f := Fast.Geo.fits (ps.length+qs.length)
  unfold Fast.Geo.Step Fast.Geo.width at rv
  unfold Fast.Geo.width at f
  rw [Fast.Arith.width_eq] at rv f
  exact ⟨f,v,_,rv,ev,Fast.Geo.natural (ps.length+qs.length) Fast.Geo.factor⟩

/-- The addition-and-shift time is little-o of every fixed-loss envelope.
For Q=q+1 the reference time is (n+1)√K H^(-1/4+1/(4Q)).
After taking the 4Q-th power the saving exceeds any prescribed factor D.
The program is independent of both parameters. -/
theorem every_fixed_loss :
    ∃ p : Code, p.addShift ∧ ∀ q D : Nat, ∃ n₀ : Nat, ∀ xs : List Nat,
      let n := xs.length
      let K := n.log2 + 1
      let H := K.log2 + 1
      let Q := q+1
      n₀ ≤ n → (∀ y ∈ xs, y < Nat.pow 2 (16 * (K+1))) →
      ∃ out t, Run (128*(K+1)) (64*Nat.pow 2 K) p (init n) (start xs) out t ∧
        out 1 0 = inversions xs ∧
        D * Nat.pow t (4*Q) * Nat.pow H Q ≤ Nat.pow (n+1) (4*Q) * Nat.pow K (2*Q) * H := by
  obtain ⟨p,c,hp,h⟩ := multiplication_free_inversion_bound
  refine ⟨p,hp,?_⟩
  intro q D
  refine ⟨Fast.Tab.starting (q+1) D c,?_⟩
  intro xs
  dsimp only
  intro hn hx
  obtain ⟨_,_,out,t,hr,ho,ht⟩ := h xs hx
  refine ⟨out,t,hr,ho,Fast.Tab.fixed_loss hn rfl rfl (ht.trans ?_)⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (min_le_left _ _)))

end Inv.RAM
