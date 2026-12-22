module

public import RangeMode.FineHybrid

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Thin Ladder Sweep Jump Deep Packed Probe Digits
def Fits (w : Nat) (m : Mem) := ∀ i, (m i).natAbs < 2^w

theorem cat {w : Nat} {a b : Mem} (n : Nat) (ha : Fits w a) (hb : Fits w b) :
    Fits w (Thin.append n a b) := by
  intro i
  unfold Thin.append
  split
  · exact ha _
  exact hb _

theorem palette {A : List Nat} {w : Nat} (keys : ∀ x ∈ A, x<2^w) (p : Base) :
    Fits w (p.keyMem A) := by
  intro i
  change p.key A i < 2^w
  unfold Base.key
  cases he : (p.keys A)[i]? with
  | none => exact Nat.pow_pos (by decide)
  | some x =>
    have hx : x ∈ order A := List.mem_of_mem_take (List.mem_of_getElem? he)
    rw [order,List.mem_mergeSort] at hx
    exact keys x (((heavy_spec _ _ _).2 x).mp hx).1

theorem tier {n t q w : Nat} {f : Vec} (h : BoundedRow f n) (hn : n<2^w)
    (ht : t≤w) (hq : q<2^w) : Fits w (layer q t f) := by
  intro i
  unfold layer pack record
  split
  · have := threshold_le q (coarse t f) (i/3+1)
    simp only [Int.natAbs_natCast,owner]; omega
  split
  · simp only [Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (maskWord_lt ..) (Nat.pow_le_pow_right (by decide) ht)
  simp only [Int.natAbs_natCast]
  exact Nat.lt_of_le_of_lt (h.cap _) hn

theorem jump {n t pages w : Nat} {f : Vec} (h : BoundedRow f n) (hn : n<2^w)
    (ht : t≤w) (hp : 0<t) (hq : pages*t*t*t*t<2^w) : Fits w (Four.write pages t f) := by
  have h₃ := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hq
  have h₂ := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) h₃
  have h₁ := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) h₂
  have h₀ := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) h₁
  have he := (((h.coarse t).coarse t).coarse t).coarse t
  have hm : Fits w (Jump.table t) := by
    intro i
    simp only [Jump.table,pack,Int.natAbs_natCast]
    apply Nat.lt_of_le_of_lt (Subset.weight_bound ..)
    exact Nat.lt_trans (Nat.mod_lt _ hp) (Nat.lt_of_le_of_lt ht Nat.lt_two_pow_self)
  exact cat _ (fun _ => Nat.lt_of_le_of_lt (he.cap _) hn)
    (cat _ hm (cat _ (fun i => Nat.lt_of_le_of_lt (he.cap i) hn)
      (cat _ (tier (((h.coarse t).coarse t).coarse t) hn ht h₀)
        (cat _ (tier ((h.coarse t).coarse t) hn ht h₁)
          (cat _ (tier (h.coarse t) hn ht h₂) (tier h hn ht h₃))))))


theorem directories {A : List Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Linked c A.length a) (keys : ∀ x ∈ A, x<2^width A.length) :
    let s := a.board
    Fits (width A.length) (Thin.append s.p.p.d (s.p.p.keyMem A)
      (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))) := by
  intro s
  have hl := h.schedule.top
  have hw : a.t ≤ width A.length := by
    have := a.ample; unfold Band.Params.L at hl; unfold width RAM.words; omega
  have hq : a.N*a.N < 2^width A.length := by
    rw [Band.Params.N,← Nat.pow_add,hl]
    exact Nat.pow_lt_pow_right (by decide) (by unfold width RAM.words; omega)
  have hr : A.length < s.Q*s.B := by
    change A.length < a.common.Q*a.B
    rw [a.eq_q]; exact h.clock.low
  have ht : s.pages*s.p.a.b.p.t*s.p.a.b.p.t*s.p.a.b.p.t*s.p.a.b.p.t < 2^width A.length := by
    change a.pages*a.t*a.t*a.t*a.t < _
    rw [a.jumps]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans a.dq a.QN) a.QN) hq
  refine cat _ (palette keys _) (jump (Base.rows (p:=s.p.p) (A:=A) hr).bounded
    (Nat.lt_of_le_of_lt (s.p.p.extent A) ?_) hw a.tp ht)
  have := cap_fits h.clock.pos
  unfold Concrete.cap at this; omega

/-- Exact residual width obligation, including padding of the saved array. -/
theorem high_width {A : List Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Linked c A.length a) (keys : ∀ x ∈ A, x<2^width A.length) :
    let s := a.board
    Fits (width A.length) (read (data s A)) ↔
      ∀ i < s.f.volume A, (s.f.write A i).natAbs < 2^width A.length := by
  intro s
  have ha := directories h keys
  have he := reads (cells s A)
    (Thin.append s.p.p.d (s.p.p.keyMem A)
      (Thin.append (s.jumps A.length) (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A))
        (s.f.write A)))
  change Agrees _ (read (data s A)) _ at he
  unfold cells at he
  constructor
  · intro hw i hi
    have hu := hw (s.p.p.d+(s.jumps A.length+i))
    rw [he _ (by omega)] at hu
    simpa [Thin.append,show ¬s.p.p.d+(s.jumps A.length+i)<s.p.p.d by omega,
      show ¬s.jumps A.length+i<s.jumps A.length by omega] using hu
  intro hw i
  by_cases hi : i<cells s A
  · unfold cells at hi
    rw [he i hi]
    have hp := ha i
    change (Thin.append s.p.p.d (s.p.p.keyMem A)
      (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P A)) i).natAbs < _ at hp
    simp only [Thin.append] at hp ⊢
    split
    · rename_i h₀; rwa [ite_eq_left h₀] at hp
    · rename_i h₀; rw [ite_eq_right h₀] at hp
      split
      · exact hp
      exact hw _ (by omega)
  have hn : (data s A).size ≤ i := by simp [data,saveArray,Nat.le_of_not_lt hi]
  rw [read,Array.getElem?_eq_none hn]; exact Nat.pow_pos (by decide)

end RangeMode.Fine
