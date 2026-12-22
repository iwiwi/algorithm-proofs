module

public import Interval.CompactCode
public import Interval.Collection

@[expose] public section

namespace Interval.Compact
open Retention Direct
variable {τ : Domain} {X : Times τ} {b x : Nat} {p : Pool} {f : Fresh}
  {A : List Nat} {t : Table τ} {g : Mask}

def atRank (X : Times τ) (x : Nat) : Rope τ → Option Out
  | .run a => tagVal X a
  | .node _ _ _ y l r => if x < y.val X then atRank X x l else atRank X x r

theorem represented {a : Nat} {r : Rope τ}
    (s : Rope.Shows X g a b r) (lo : a ≤ x) (hi : x < b) : atRank X x r = g x := by
  induction s with
  | run _ _ same => exact same _ lo hi
  | fork _ _ _ _ il ir =>
    rw [Rope.fork,atRank]
    split
    · exact il lo (by assumption)
    · exact ir (by omega) hi

def trimMask (X : Times τ) (t : Table τ) (x : Nat) : Option Out :=
  (atRank X x t.mask).bind packed

def whole (X : Times τ) (t : Table τ) (x : Nat) :=
  (atRank X x t.full).getD ⟨0,x⟩

theorem accurate (ok : DataOK X b p f A t) (le : x ≤ b) :
    whole X t x = scan p x := by
  obtain ⟨F,s,h⟩ := ok.full
  rw [whole,represented s (Nat.zero_le _) (Nat.lt_succ_of_le le)]
  exact h _ (Nat.zero_le _) le

theorem trimmed (ok : DataOK X b p f A t) : ValidMask b p f A (trimMask X t) := by
  obtain ⟨F,s,h⟩ := ok.mask
  intro x le
  have rule := h x (Nat.zero_le _) le
  rw [trimMask,represented s (Nat.zero_le _) (Nat.lt_succ_of_le le)]
  cases eq : F x with
  | none => rw [eq,Label] at rule; exact fun _ => rule
  | some y =>
    rw [eq,Label] at rule
    obtain ⟨rfl,_,m⟩ := rule
    simp only [Option.bind_some,packed]
    split
    · exact fun h => False.elim (by omega)
    · exact ⟨rfl,by omega,m⟩

def normalized (X : Times τ) (t : Table τ) (b x : Nat) : Option Out :=
  if (List.range (b+1)).any (fun y =>
      decide (whole X t x = whole X t y) && (trimMask X t y).isSome)
  then some (whole X t x) else none

theorem normalized_eq (ok : DataOK X b p f A t) (le : x ≤ b) :
    normalized X t b x = saturate b p (trimMask X t) x := by
  have eq : (List.range (b+1)).any (fun y =>
      decide (whole X t x = whole X t y) && (trimMask X t y).isSome) = true ↔
      Retention.Covered b p (trimMask X t) x := by
    simp only [List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
      decide_eq_true_eq,Option.isSome_iff_ne_none,Retention.Covered]
    exact exists_congr fun i => and_congr_right fun h => by rw [accurate ok h,accurate ok le]
  unfold normalized saturate
  split <;> rename_i h
  · rw [ite_eq_left (eq.mp h),accurate ok le]
  · rw [ite_eq_right (mt eq.mpr h)]

def page (g : Mask) (b : Nat) : Code :=
  if g 0 = none ∧ cuts g b = [] then [] else encode g b

theorem read_page (g : Mask) (le : x ≤ b) : read (page g b) x = g x := by
  rw [page]
  split
  next zero =>
    have e := decode g le
    rw [encode,starts,zero.2] at e
    simpa [read,zero.1] using e
  · exact decode g le

theorem cuts_agree {h : Mask} (eq : ∀ i, i ≤ b → g i = h i) : cuts g b = cuts h b := by
  unfold cuts
  congr 1
  apply List.filter_congr
  intro i m
  have := List.mem_range.mp m
  rw [eq i (by omega),eq (i+1) (by omega)]

theorem page_agree {h : Mask} (eq : ∀ i, i ≤ b → g i = h i) : page g b = page h b := by
  have ce := cuts_agree eq
  simp only [page,eq 0 (Nat.zero_le _),ce,encode,starts]
  split
  · rfl
  · apply List.map_congr_left
    intro i hi
    rw [eq i (within h b i hi)]

def exportPage (X : Times τ) (t : Table τ) (b : Nat) := page (normalized X t b) b

theorem export_eq (ok : DataOK X b p f A t) :
    exportPage X t b = page (saturate b p (trimMask X t)) b :=
  page_agree (fun _ => normalized_eq ok)

theorem overlay (ok : DataOK X b p f A t) (ord : Sorted p) (le : x ≤ b) :
    (read (exportPage X t b) x).or (packed (scan (baseOf f p) x)) = packed (scan p x) := by
  rw [export_eq ok,read_page _ le]
  exact collect_value ord (trimmed ok) le

theorem nonempty (h : page g b ≠ []) : ∃ i, i ≤ b ∧ g i ≠ none := by
  apply Classical.byContradiction
  intro z
  have zero (i : Nat) (le : i ≤ b) : g i = none :=
    Decidable.byContradiction fun ne => z ⟨i,le,ne⟩
  have ve : cuts g b = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    have v := mem_cut.mp m
    exact v.2.2 ((zero _ (by omega)).trans (zero _ v.2.1).symm)
  exact h (ite_eq_left ⟨zero _ (Nat.zero_le _),ve⟩)

theorem informative (ok : DataOK X b p f A t) (reg : Regular (scan p) b)
    (stored : exportPage X t b ≠ []) : Retention.high p ∧ 0 < A.length := by
  rw [export_eq ok] at stored
  obtain ⟨i,le,hit⟩ := nonempty stored
  have h := saturate_good (trimmed ok) i le
  cases eq : saturate b p (trimMask X t) i with
  | none => contradiction
  | some y =>
    rw [eq,Good] at h
    obtain ⟨rfl,hi,m⟩ := h
    have len := List.length_pos_of_mem m
    rw [imageOf,List.length_map] at len
    exact ⟨Nat.le_trans hi (reg.count (Nat.zero_le i) le).1,len⟩

theorem export_size (ok : DataOK X b p f A t) (reg : Regular (scan p) b) :
    (exportPage X t b).length ≤ 5*min A.length (outputs b p) := by
  by_cases q : exportPage X t b = []
  · rw [q]; exact Nat.zero_le _
  obtain ⟨highP,pos⟩ := informative ok reg q
  have nz := high_positive _ b highP
  have h := sparse_runs reg (trimmed ok) (within _ b) (alternate _ _) (separated _ _)
  rw [export_eq ok,page]
  split
  · exact Nat.zero_le _
  · rw [encode,List.length_map]
    rw [outputs,ite_eq_left highP] at nz ⊢
    omega

end Interval.Compact
