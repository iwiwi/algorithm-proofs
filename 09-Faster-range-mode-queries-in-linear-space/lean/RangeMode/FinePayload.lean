module

public import RangeMode.FineUniform

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Thin Ladder Probe

def Bounded (w n : Nat) (m : Mem) := ∀ i<n, (m i).natAbs < 2^w

theorem split_bound {a b : Mem} {w n k : Nat} :
    Bounded w (n+k) (Thin.append n a b) ↔ Bounded w n a ∧ Bounded w k b := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [Thin.append,hi] using h i (by omega)
    · intro i hi
      simpa [Thin.append,show ¬n+i<n by omega] using h (n+i) (by omega)
  rintro ⟨ha,hb⟩ i hi
  rw [Thin.append]
  split
  · exact ha _ (by assumption)
  exact hb _ (by omega)

theorem cat_bound {w n : Nat} {k : Nat → Nat} {m : Nat → Mem} :
    Bounded w (total n k) (Ladder.concat k m n) ↔ ∀ i<n, Bounded w (k i) (m i) := by
  induction n with
  | zero => simp [total,Bounded]
  | succ n ih =>
    rw [total,Ladder.concat,split_bound,ih]
    constructor
    · rintro ⟨h,h'⟩ i hi
      by_cases he : i=n
      · rwa [he]
      exact h i (by omega)
    intro h
    exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem small_offset {i n : Nat} {k : Nat → Nat} (hi : i≤n) : total i k ≤ total n k := by
  induction n with
  | zero => simp [show i=0 by omega]
  | succ n ih =>
    by_cases he : i=n+1
    · simp [he]
    change total i k ≤ total n k + k n
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem table_bound {w n : Nat} {k : Nat → Nat} {m : Nat → Mem}
    (h : storage n k < 2^w) :
    Bounded w (storage n k) (assemble n k m) ↔ ∀ i<n, Bounded w (k i) (m i) := by
  rw [assemble,storage,split_bound,cat_bound,and_iff_right]
  intro i hi
  simp only [Int.natAbs_natCast]
  exact Nat.lt_of_le_of_lt (small_offset (Nat.le_of_lt hi)) (by unfold storage at h; omega)

theorem course_bound {n : Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Linked c n a) {i : Nat} (hi : i≤a.u) (A : List Nat) :
    Bounded (width n) (a.course i).lc ((a.course i).table A) := by
  let z := a.course i
  have hn : 0<n := h.clock.pos
  have hl := h.schedule.top
  have ht : z.t≤n.log2+1 := by
    change a.t≤_; have := a.ample; unfold Band.Params.L at hl; omega
  have hq : z.q≤2^(n.log2+1) := by
    have hs : 0<a.stride i := Nat.pow_pos (by decide)
    change a.cuts i ≤ _
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ hs)
    rw [a.cut_eq hi, ← hl]; exact a.QN
  have hc := cap_fits hn
  have h₁ : 2^ (n.log2+1) ≤ 2*n := (Deep.cutoff n hn).2
  have h₂ : Unsigned (z.table A) z.lc (2^width n) := by
    unfold cap at hc
    refine unsigned_append (Contour.select_fields (by have := h.clock.len; omega))
      (unsigned_pack (fun k _ => Contour.row_fields (z.path_ok A k) z.ht ?_ hq ?_ ?_ ?_))
    · exact (Nat.div_mul_cancel z.tabs).symm
    · have := Nat.div_le_self z.q z.t; omega
    · exact Nat.pow_le_pow_right (by decide) (by unfold width RAM.words; omega)
    exact Nat.pow_le_pow_right (by decide) (by unfold width RAM.words; omega)
  intro j hj
  obtain ⟨hh,hu⟩ := h₂ j hj
  change (z.table A j).natAbs < _
  omega

theorem payload_width {A : List Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Linked c A.length a) (keys : ∀ x ∈ A, x<2^width A.length) :
    Fits (width A.length) (read (data a.board A)) ↔
    ∀ i≤a.u, Bounded (width A.length) ((a.level i).size A) ((a.level i).write A) := by
  have hn := h.clock.pos
  have hw := h.space
  have hb : a.stack.volume A < 2^width A.length := by
    have he : a.stack.volume A ≤ 1401*a.W := a.stack_space A
    apply Nat.lt_of_le_of_lt (show a.stack.volume A≤2^13*A.length by omega)
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide : 0<2^13))
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold width RAM.words; omega)
  apply (high_width h keys).trans
  change Bounded _ (a.stack.volume A) (a.stack.write A) ↔ _
  rw [Band.Stack.write,Band.Stack.volume,table_bound hb]
  have he (i : Nat) (hi : i≤a.u) : (a.level i).p.z=a.course i := by
    by_cases hi' : i<a.u
    · rw [Band.Params.level,dite_eq_left hi']; rfl
    rw [show i=a.u by omega,a.last_eq]; rfl
  simp only [Band.Params.stack,Band.Layer.words,Band.Layer.image,split_bound,Nat.lt_succ_iff]
  constructor
  · exact fun t i hi => (t i hi).2
  intro hx i hi
  refine ⟨?_,hx i hi⟩
  rw [he i hi]
  exact course_bound h hi A

end RangeMode.Fine
