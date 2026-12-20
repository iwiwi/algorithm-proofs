module

public import DynamicLIS.SquareExecute

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

variable [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [DecidableLE K]

def preparation (b : Nat) := initialCost b + b*b + b + 2

def generation (b : Nat) := preparation b + b*allowance b

structure Banks (b i : Nat) (D : Store K) : Prop where
  live : D.live.heap.used≤generation b+i*allowance b
  shadow : D.shadow.heap.used≤i*allowance b

def Real (b : Nat) (ws : List K) (D : Store K) :=
  ∃ i x y,Holds b i ws x y ∧ Rep (limit b) D.live x ∧ Rep (limit b) D.shadow y ∧ Banks b i D

theorem Banks.advance (hold : Banks b i D) (hi : i<b)
    (hl : R.heap.used≤D.live.heap.used+allowance b)
    (hs : S.heap.used≤D.shadow.heap.used+allowance b) :
    Banks b (nextTick b i) (promote R S (ends b i)) := by
  have h₁ := hold.live
  have h₂ := hold.shadow
  have h := Nat.mul_le_mul_right (allowance b) (show i+1≤b by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  by_cases he : ends b i=true
  · simp only [nextTick,promote,he,↓reduceIte]
    exact ⟨by simp only [generation];omega,Nat.zero_le _⟩
  simp only [nextTick,promote,ite_eq_right he]
  constructor <;> simp only [Nat.add_mul,Nat.one_mul] <;> omega

theorem Real.advance (hold : Real b ws D) (he : ed.legal (b*b) ws) :
    ∃ E t,t≤allowance b ∧ Journey (limit b) (.beginEdit D ed) t (finalize E) ∧
      Real b (ed.apply ws) E := by
  obtain ⟨i,x,y,h,hl,hs,hbanks⟩ := hold
  obtain ⟨z,k,part,p,q,hr⟩ := round_ok h he
  have hw := (limits b).1
  obtain ⟨R,S,t,ht,hj,hf,hg,hu,hv⟩ := execute_round hr hl hs
    (Nat.le_trans (edit_rank he) (by omega))
  have hnext := hbanks.advance h.bound.1 hu hv
  refine ⟨_,_,ht,hj,_,_,_,hr.valid,?_,?_,hnext⟩
  · by_cases hend : ends b i=true
    · simp only [promote,primaryNext,hend,↓reduceIte]
      simpa only [backupOut,hend,↓reduceIte] using hg
    simpa only [promote,primaryNext,hend,↓reduceIte] using! hf
  by_cases hend : ends b i=true
  · simp only [promote,shadowNext,hend,↓reduceIte]
    exact Rep.discard R
  simpa only [promote,shadowNext,backupOut,hend,↓reduceIte] using! hg

theorem Real.bounded (hr : Real b ws D) :
    ws.length≤b*b ∧ D.live.heap.used≤2*generation b ∧ D.shadow.heap.used≤generation b := by
  obtain ⟨i,x,y,h,_,_,hb⟩ := hr
  obtain ⟨hi,hw,_⟩ := h.bound
  have hv := Nat.mul_le_mul_right (allowance b) (Nat.le_of_lt hi)
  obtain ⟨hu,hs⟩ := hb
  unfold generation at *
  exact ⟨hw,by omega,by omega⟩

theorem Real.correct (hr : Real b ws D) : Exact ws D.report := by
  obtain ⟨i,x,y,h,hl,_,_⟩ := hr
  obtain ⟨_,_,p,rfl⟩ := h.bound
  rw [hl.report]
  exact exact_tails ws

theorem Real.safe (hr : Real b ws D) : (finalize D).safe (limit b) := by
  obtain ⟨i,x,y,h,hl,hs,_⟩ := hr
  obtain ⟨_,_,p,rfl⟩ := h.bound
  exact ⟨hl.safe,hs.safe,by rw [hl.report];exact hl.split.1.nat.2⟩

end DynamicLIS.Square.Dual
