module

public import Fast.Index

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- Number of occurrences strictly before a digit's interval. -/
def earlier (n : ℕ) (d : Tape) (k : ℕ) :=
  total n (fun i => if d i < k then 1 else 0)

/-- Frequency of a digit in the first i records. -/
def equalCount (i : ℕ) (d : Tape) (k : ℕ) :=
  total i (fun j => if d j = k then 1 else 0)

def writePos (n : ℕ) (d : Tape) (i : ℕ) :=
  earlier n d (d i) + equalCount i d (d i)

variable {n i j u k a b : ℕ} {f g x d : Tape}

theorem earlier_zero (n : ℕ) (d : Tape) : earlier n d 0 = 0 := by simp [earlier]
theorem equal_zero (d : Tape) (k : ℕ) : equalCount 0 d k = 0 := by simp [equalCount]

theorem earlier_bound (n : ℕ) (d : Tape) (k : ℕ) : earlier n d k ≤ n :=
  (total_mono (g:=fun _ => 1) (by intros; split <;> omega)).trans (by rw [total_const,mul_one])

theorem equal_bound (n : ℕ) (d : Tape) (k : ℕ) : equalCount n d k ≤ n :=
  (total_mono (g:=fun _ => 1) (by intros; split <;> omega)).trans (by rw [total_const,mul_one])

theorem earlier_succ (n : ℕ) (d : Tape) (k : ℕ) :
    earlier n d (k+1) = earlier n d k + equalCount n d k := by
  unfold earlier equalCount
  rw [← total_add]
  apply total_congr
  intro i _
  split_ifs <;> omega

theorem equal_succ (i : ℕ) (d : Tape) (k : ℕ) :
    equalCount (i+1) d k = equalCount i d k + (if d i = k then 1 else 0) :=
  total_succ _ _

theorem earlier_mono (n : ℕ) (d : Tape) (h : a ≤ b) :
    earlier n d a ≤ earlier n d b :=
  total_mono (by intros; split_ifs <;> omega)

theorem equal_mono (d : Tape) (k : ℕ) (h : i ≤ j) :
    equalCount i d k ≤ equalCount j d k := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [equal_succ]; omega

theorem writePos_before (d : Tape) (hi : i < n) :
    writePos n d i < earlier n d (d i+1) := by
  have h := equal_mono d (d i) hi
  rw [equal_succ,ite_eq_left rfl] at h
  rw [writePos,earlier_succ]
  omega

theorem writePos_lt (d : Tape) (hi : i < n) : writePos n d i < n :=
  (writePos_before d hi).trans_le (earlier_bound _ _ _)

theorem writePos_sort (hi : i < n) (hj : j < n) :
    writePos n d i < writePos n d j ↔ d i < d j ∨ d i=d j ∧ i<j := by
  have before (s t : ℕ) (hs : s < n) (h : d s < d t) :
      writePos n d s < writePos n d t :=
    (writePos_before d hs).trans_le
      ((earlier_mono n d h).trans (Nat.le_add_right _ _))
  rcases lt_trichotomy (d i) (d j) with e|e|e
  · exact iff_of_true (before i j hi e) (.inl e)
  · have h (a b : ℕ) (g : a < b) :
        equalCount a d (d a) < equalCount b d (d a) := by
      have := equal_mono d (d a) g
      rw [equal_succ,ite_eq_left rfl] at this
      omega
    rw [writePos,writePos,e]
    rcases lt_trichotomy i j with f|f|f
    · have := h i j f
      rw [e] at this
      omega
    · subst j; omega
    have := h j i f
    omega
  have := before j i hj e
  omega

theorem pos_listing (n : ℕ) (d : Tape) : Listing n (writePos n d) := by
  refine ⟨fun _ h => writePos_lt d h,?_⟩
  intro i hi j hj e
  have h := writePos_sort (d:=d) hi hj
  have k := writePos_sort (d:=d) hj hi
  omega

theorem scatter_listing (hf : Listing n f) (hd : Listing n d)
    (hw : ∀ i, i < n → g (d i)=f i) : Listing n g := by
  constructor
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := hd.surj _ hi
    rw [hw _ ha]
    exact hf.range _ ha
  intro i hi j hj e
  obtain ⟨a,ha,rfl⟩ := hd.surj _ hi
  obtain ⟨b,hb,rfl⟩ := hd.surj _ hj
  rw [hw _ ha,hw _ hb] at e
  rw [hf.inj _ ha _ hb e]

def radixDigit (x f : Tape) (u b i : ℕ) := x (f i)/u%b

theorem stable_pass (hf : OrderedAt n f x u) (hd : d = radixDigit x f u b)
    (hw : ∀ i, i < n → g (writePos n d i)=f i) : OrderedAt n g x (u*b) := by
  have hp := pos_listing n d
  refine ⟨scatter_listing hf.toListing hp hw,?_⟩
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := hp.surj _ hi
  obtain ⟨c,hc,rfl⟩ := hp.surj _ hj
  rw [hw _ ha,hw _ hc]
  have e := (writePos_sort ha hc).mp hij
  have eq (s : ℕ) : x (f s) % (u*b) / u = d s := by
    rw [Nat.mod_mul_right_div_self,hd]; rfl
  have low (s : ℕ) : x (f s) % (u*b) % u = x (f s) % u := Nat.mod_mul_right_mod _ _ _
  rcases e with e|⟨e,l⟩
  · left
    rw [lt_split (b:=u),eq,eq]
    exact Or.inl e
  rcases hf.lt a ha c hc l with y|⟨y,z⟩
  · left
    rw [lt_split (b:=u),eq,eq,low,low]
    exact Or.inr ⟨e,y⟩
  right
  rw [hd] at e
  unfold radixDigit at e
  rw [Nat.mod_mul,Nat.mod_mul (x:=x (f c)),e,y]
  exact ⟨rfl,z⟩

end Fast.Tab
