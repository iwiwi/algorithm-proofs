module

public import Convolution.Heavy.Build

@[expose] public section
set_option autoImplicit false

/-! Divide the row by position. Adding the first entry to every piece
also makes the possible empty last piece safe to scan. -/

namespace MSSC.Heavy

def numbered (l : List Item) := l.zip (List.range l.length)
def index (m : Nat) (a : Item × Nat) := (a.2/m,a.1)
def pieces (m : Nat) (l : List Item) := group ((numbered l).map (index m))

def part (m : Nat) (l : List Item) (j : Nat) := l.headD blank :: pieces m l j
def ids (m : Nat) (l : List Item) := List.range (l.length/m+1)
def leastAt (q : Digit) (l : List Item) := Wide.least (l.map q.val)
def partialMin (q : Digit) (m : Nat) (l : List Item) (j : Nat) :=
  leastAt q (part m l j)

variable {m : Nat} {l : List Item} {a : Item}

theorem count_ids (m : Nat) (l : List Item) : (ids m l).length = l.length/m+1 :=
  List.length_range

theorem bounded_ids (m : Nat) (l : List Item) :
    (ids m l).length*m ≤ l.length + m := by
  rw [count_ids,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem interval (h : 0 < m) (j k : Nat) :
    mass (List.range k) (fun i => hit (i/m=j)) ≤ min m (k-j*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,mass_append,mass_cons,mass_nil]
    by_cases e : k/m=j
    · rw [hit_yes e]
      have hl := Nat.div_mul_le_self k m
      have hu : k < (k/m+1)*m := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
      rw [e,Nat.add_mul,Nat.one_mul] at hu
      rw [e] at hl
      omega
    · rw [hit_no e]; omega

theorem piece_length (h : 0 < m) (l : List Item) (j : Nat) : (part m l j).length ≤ m+1 := by
  rw [part,List.length_cons]
  apply Nat.add_le_add_right
  rw [pieces,group,List.length_map,length_by_decide,mass_map]
  apply Nat.le_trans _ (Nat.le_trans (interval h j l.length) (Nat.min_le_left ..))
  exact subsample l (List.range l.length) fun i => hit (i/m=j)

theorem head_in (h : 0 < l.length) : l.headD blank ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => exact List.mem_cons_self ..

theorem part_mem {j : Nat} (h : 0 < l.length) (ha : a ∈ part m l j) : a ∈ l := by
  rcases List.mem_cons.mp ha with rfl|h'
  · exact head_in h
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (group_mem.mp h')
  exact (Prod.mk.inj e).2 ▸ (List.of_mem_zip ht).1

theorem included (ha : a ∈ l) (m : Nat) : ∃ j ∈ ids m l, a ∈ part m l j := by
  have e : (numbered l).map Prod.fst = l := List.map_fst_zip (by simp)
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (e.symm ▸ ha : a ∈ (numbered l).map Prod.fst)
  have hj : t.2 < l.length := List.mem_range.mp (List.of_mem_zip ht).2
  refine ⟨t.2/m,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hj))),?_⟩
  exact List.mem_cons_of_mem _ (group_mem.mpr (List.mem_map.mpr ⟨t,ht,by rw [← e]; rfl⟩))

theorem piece_min (q : Digit) (m j : Nat) (l : List Item) :
    partialMin q m l j ∈ (part m l j).map q.val ∧
      ∀ a ∈ part m l j, partialMin q m l j ≤ q.val a := by
  have hp : 0 < ((part m l j).map q.val).length := by simp [part]
  exact ⟨(Wide.least_spec hp).1,fun a ha =>
    (Wide.least_spec hp).2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem aggregate (q : Digit) (m : Nat) (h : 0 < l.length) :
    Wide.least ((ids m l).map (partialMin q m l)) = leastAt q l := by
  have h₁ := Wide.least_spec (show 0 < ((ids m l).map (partialMin q m l)).length by simp [ids])
  have h₂ := Wide.least_spec (show 0 < (l.map q.val).length by simpa)
  obtain ⟨j,_,e⟩ := List.mem_map.mp h₁.1
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (piece_min q m j l).1
  obtain ⟨t,ht,hf⟩ := List.mem_map.mp h₂.1
  obtain ⟨i,hi,hu⟩ := included ht m
  have := (piece_min q m i l).2 _ hu
  have := h₁.2 _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have := h₂.2 _ (List.mem_map.mpr ⟨a,part_mem h ha,rfl⟩)
  unfold leastAt
  omega

end MSSC.Heavy
