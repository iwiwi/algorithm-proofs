module

public import RangeMode.AgSimTape
public import RangeMode.AgReadList

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def every (n : Nat) (b : Nat → Bool) := (List.range n).all b

theorem every_iff {n : Nat} {b : Nat → Bool} : every n b ↔ ∀ j<n, b j := by
  simp [every]

def countsOK (A : List Nat) (l z x : Nat) :=
  let xs := slice A l z
  decide (0<xs.count x) &&
    every A.length (fun i => decide (xs.count (nth A i)≤xs.count x))

theorem countsOK_iff {A : List Nat} {l z x : Nat} (hl : l<z) (hz : z≤A.length) :
    countsOK A l z x ↔ Exact A l z x := by
  simp only [countsOK,Bool.and_eq_true,every_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨hl,hz,mode_of_positive hp ?_⟩
    intro y
    by_cases hy : y∈A
    · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
      simpa [nth_in hi,he] using hm i hi
    exact Nat.le_trans (slice_count_bound l z y)
      (Nat.le_trans (Nat.le_of_eq (List.count_eq_zero_of_not_mem hy)) (Nat.zero_le _))
  rintro ⟨_,_,hp,hm⟩
  exact ⟨List.count_pos_iff.mpr hp,fun _ _ => hm _⟩

variable {I : Type} {e : Env I} {n t l z x : I → Nat} {b : I → Nat → Bool}
  {A : I → List Nat}

theorem Test.every (he : Room e) (hn : Know e n)
    (hx : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Test g (fun i => b (f i) (j i)) (fun i => t (f i))) :
    Test e (fun i => AG.every (n i) (b i)) (fun i => steps (n i) (t i)) := by
  apply sweep (a:=fun i j => Probe.bit (AG.every j (b i))) he hn he.one
  intro J g f j hf hj hi hb
  apply Test.congr ((Flag.atTime (b:=fun i => AG.every (j i) (b (f i))) hb _).and (hx hf hj hi))
  intro i; simp [AG.every,List.range_succ]

theorem RandomList.hits (p : RandomList e A) (he : Room e)
    (hw : Word e (fun i => (A i).length)) (hx : Know e x)
    (hz : Know e z) (hs : ∀ i, z i≤(A i).length) :
    Eval e (fun i => ((A i).take (z i)).count (x i)) (fun i => (A i).length) := by
  let r i j := ((A i).take j).count (x i)
  have h₀ : Know e (fun i => r i 0) := (Know.zero _).congr (by simp [r])
  apply (sweep (a:=r) (t:=fun _ => 0) he hz h₀ _).mono
    (fun i => by rw [steps,Nat.mul_one]; exact hs i)
  intro J g f j hf hj hi ha
  have hl i := Nat.lt_of_lt_of_le (hi i) (hs _)
  have hr := (p.pull hf).cell hj hl
  apply (ha.add (Flag.eq (he.pull hf) hr (hx.pull hf)) _).congr
  · intro i
    unfold r; rw [Positions.step (hl i)]; simp [bit,nth,Positions.key]
    exact ite_congr decide_eq_true_eq (fun _ => rfl) (fun _ => rfl)
  apply (hw.pull hf).le
  intro i
  have hh := List.count_le_length (a:=x (f i)) (l:=(A (f i)).take (j i))
  simp only [List.length_take] at hh
  have := hl i
  unfold r bit; split <;> omega

theorem RandomList.rangeCount (p : RandomList e A) (he : Room e)
    (hw : Word e (fun i => (A i).length)) (hx : Know e x)
    (hl : Know e l) (hz : Know e z) (hs : ∀ i, z i≤(A i).length) (hp : ∀ i, l i≤z i) :
    Eval e (fun i => (slice (A i) (l i) (z i)).count (x i)) (fun i => (A i).length) := by
  apply ((p.hits he hw hx hz hs).sub
    (p.hits he hw hx hl (fun i => Nat.le_trans (hp i) (hs i)))).congr
  intro i; rw [Positions.count_diff _ _ (hp i),Nat.add_sub_cancel_left]

theorem RandomList.modeTest (p : RandomList e A) (he : Room e)
    (hw : Word e (fun i => (A i).length)) (hx : Know e x)
    (hl : Know e l) (hz : Know e z) (hs : ∀ i, z i≤(A i).length) (hp : ∀ i, l i≤z i) :
    Test e (fun i => countsOK (A i) (l i) (z i) (x i))
      (fun i => steps (A i).length (A i).length) := by
  have hv := p.rangeCount he hw hx hl hz hs hp
  apply Test.and
  · exact (Test.lt he ((Know.zero _).eval _) hv).mono
      (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply Test.every he p.1
  intro J g f j hf hj hi
  have ha := p.pull hf
  exact Test.le (he.pull hf) (ha.rangeCount (he.pull hf) (hw.pull hf)
    (ha.cell hj hi) (hl.pull hf) (hz.pull hf) (fun _ => hs _) (fun _ => hp _)) (hv.pull hf)

namespace Monitor

def result (q : Program) (A : List Nat) (m : Tape) (u l z : Nat) (s : State) :=
  haltBit q s &&
    every u (fun i => decide (s.mem i=m i)) &&
    countsOK A l z (s.reg 0)

theorem result_iff {q : Program} {A : List Nat} {h t l z : Nat} {m : Tape}
    (ht : 0<t) (hl : l<z) (hz : z≤A.length) :
    result q A m (h+t) l z (trial q A h m t l z) ↔ Serves q A h m t l z := by
  rw [verdict ht]
  simp only [result,Bool.and_eq_true,haltBit,decide_eq_true_eq,every_iff,countsOK_iff hl hz,
    EqTo,stopped,and_assoc]

variable {q : Program} {h U w : I → Nat} {m : I → Tape} {s : I → State}

theorem Visible.resultTest (p : Visible e q s) (a : Limits e q h U w)
    (ha : RandomList e A) (hw : Word e (fun i => (A i).length)) (hm : Instant e m)
    (hl : Know e l) (hz : Know e z) (hs : ∀ i, z i≤(A i).length) (hp : ∀ i, l i≤z i) :
    Test e (fun i => result q (A i) (m i) (U i) (l i) (z i) (s i))
      (fun i => U i+steps (A i).length (A i).length) := by
  refine ((p.halt a.room).atTime _ |>.and ?_).and ?_
  · refine (Test.every (t:=fun _ => 0) a.room a.top ?_).mono
      (fun i => by rw [steps,Nat.mul_one]; exact Nat.le_add_right ..)
    intro J g f j hf hj _
    exact Flag.eq (a.room.pull hf) (p.memory.get hf hj) (hm.get hf hj)
  have h0 := p.reg a 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) (length_le q))
  exact (ha.modeTest a.room hw h0 hl hz hs hp).mono (fun _ => Nat.le_add_left ..)

end Monitor

end RangeMode.AG
