module

public import RangeMode.Arms

@[expose] public section

/-! Realizing a nondecreasing family of histograms as nested prefixes. -/
namespace RangeMode.Patch
open Probe

abbrev Counts := Nat → Nat

def emit (F : Counts) : Nat → List Nat
  | 0 => []
  | k+1 => emit F k ++ List.replicate (F k) k

theorem emit_length (F : Counts) (K : Nat) : (emit F K).length = total K F := by
  induction K with
  | zero => rfl
  | succ k ih => rw [emit,List.length_append,List.length_replicate,ih,total]

theorem emit_count (F : Counts) (K z : Nat) : (emit F K).count z = if z < K then F z else 0 := by
  induction K with
  | zero => simp [emit]
  | succ k ih =>
    rw [emit,List.count_append,ih,List.count_replicate]
    by_cases he : k = z
    · subst k; simp
    · simp only [beq_iff_eq,ite_eq_right he,Nat.add_zero]
      split <;> split <;> omega

def layers (K : Nat) (F : Nat → Counts) : Nat → List Nat
  | 0 => emit (F 0) K
  | i+1 => layers K F i ++ emit (fun z => F (i+1) z - F i z) K

def Growing (F : Nat → Counts) : Prop := ∀ ⦃i j⦄, i ≤ j → ∀ z, F i z ≤ F j z

theorem layers_length {F : Nat → Counts} (hf : Growing F) (K i : Nat) :
    (layers K F i).length = total K (F i) := by
  induction i with
  | zero => exact emit_length _ _
  | succ i ih =>
    rw [layers,List.length_append,ih,emit_length,← total_add]
    exact total_congr (fun z _ => Nat.add_sub_of_le (hf (Nat.le_succ _) z))

theorem layers_count {F : Nat → Counts} (hf : Growing F) (K i z : Nat) :
    (layers K F i).count z = if z < K then F i z else 0 := by
  induction i with
  | zero => exact emit_count _ _ _
  | succ i ih =>
    rw [layers,List.count_append,ih,emit_count]
    split
    · exact Nat.add_sub_of_le (hf (Nat.le_succ _) z)
    · rfl

theorem nested {i j : Nat} (hi : i ≤ j) (K : Nat) (F : Nat → Counts) :
    ∃ U, layers K F j = layers K F i ++ U := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    exact ⟨[],by rw [this,List.append_nil]⟩
  | succ j ih =>
    by_cases he : i = j+1
    · exact ⟨[],by rw [he,List.append_nil]⟩
    obtain ⟨U,hu⟩ := ih (by omega)
    refine ⟨U ++ emit (fun z => F (j+1) z - F j z) K,?_⟩
    rw [layers,hu,List.append_assoc]

theorem nested_len {i j : Nat} (hi : i ≤ j) (K : Nat) (F : Nat → Counts) :
    (layers K F i).length ≤ (layers K F j).length := by
  obtain ⟨U,hu⟩ := nested hi K F
  rw [hu,List.length_append]; omega

def leftLayers (E : List Nat) (i : Nat) := layers (keys E) (lhs E) i
def rightLayers (E : List Nat) (j : Nat) := layers (keys E) (rhs E) j
def centerLayer (E : List Nat) := emit (fun z => core E z+1) (keys E)

/-- q is the number of cut choices. Layer q itself can be left
outside all q-by-q selected queries. -/
def hard (E : List Nat) (q pad : Nat) :=
  (leftLayers E q).reverse ++ centerLayer E ++ rightLayers E q ++ List.replicate pad 0

def lo (E : List Nat) (q i : Nat) :=
  (leftLayers E q).length - (leftLayers E i).length

def hi (E : List Nat) (q j : Nat) :=
  (leftLayers E q).length + (centerLayer E).length + (rightLayers E j).length

def piece (E : List Nat) (i j : Nat) :=
  (leftLayers E i).reverse ++ centerLayer E ++ rightLayers E j

theorem core_length (E : List Nat) : keys E ≤ (centerLayer E).length := by
  rw [centerLayer,emit_length]
  calc
    _ = total (keys E) (fun _ => 1) := by simp [total_const]
    _ ≤ _ := total_le fun _ _ => Nat.succ_pos _

theorem legal (E : List Nat) (q pad i j : Nat) (hj : j < q) :
    lo E q i < hi E q j ∧ hi E q j ≤ (hard E q pad).length := by
  have hb : (rightLayers E j).length ≤ (rightLayers E q).length := nested_len (by omega) _ _
  have hp := Nat.lt_of_lt_of_le (keys_pos E) (core_length E)
  simp only [lo,hi,hard,List.length_append,List.length_reverse]
  omega

theorem slice_hard (E : List Nat) (q pad : Nat) {i j : Nat} (h : i < q) (g : j < q) :
    slice (hard E q pad) (lo E q i) (hi E q j) = piece E i j := by
  obtain ⟨U,hu⟩ := nested (Nat.le_of_lt h) (keys E) (lhs E)
  obtain ⟨V,hv⟩ := nested (Nat.le_of_lt g) (keys E) (rhs E)
  change leftLayers E q = leftLayers E i ++ U at hu
  change rightLayers E q = rightLayers E j ++ V at hv
  have ha : hard E q pad = U.reverse ++ piece E i j ++ (V ++ List.replicate pad 0) := by
    simp only [hard,hu,hv,piece,List.reverse_append,List.append_assoc]
  have hl : lo E q i = U.reverse.length := by simp [lo,hu]
  have hr : hi E q j = U.reverse.length + (piece E i j).length := by
    simp only [hi,hu,piece,List.length_append,List.length_reverse]; omega
  rw [ha,hl,hr,extract]

theorem count_piece (E : List Nat) (i j z : Nat) :
    (piece E i j).count z = if z < keys E then score E i j z + 1 else 0 := by
  have hl : Growing (lhs E) := by intro _ _ h; exact lhs_mono E h
  have hr : Growing (rhs E) := by intro _ _ h; exact rhs_mono E h
  rw [piece,List.count_append,List.count_append,List.count_reverse,leftLayers,rightLayers,
      centerLayer,layers_count hl,layers_count hr,emit_count]
  unfold score; split <;> omega

theorem winner (E : List Nat) (q pad : Nat) {i j z : Nat} (h : i < q) (g : j < q)
    (hz : Exact (hard E q pad) (lo E q i) (hi E q j) z) : z = target E i j := by
  have hb := hz.2.2.2 (target E i j)
  rw [slice_hard E q pad h g,count_piece,count_piece,ite_eq_left (target_lt E i j)] at hb
  split at hb
  · rename_i hs
    exact (score_best E i j z hs).2 (by omega)
  · omega

theorem encoded (E : List Nat) (q pad : Nat) :
    Encodes (hard E q pad) (width E) q (lo E q) (hi E q) (decode E) := by
  constructor
  · intro i j k h g _
    right; exact ⟨Nat.sub_le_sub_left (nested_len g _ _) _,Nat.sub_le_sub_left (nested_len h _ _) _⟩
  · intro i j k h g _
    left; exact ⟨Nat.add_le_add_left (nested_len h _ _) _,Nat.add_le_add_left (nested_len g _ _) _⟩
  · exact fun i _ j hj => legal E q pad i j hj
  · intro i h j g z hz
    rw [winner E q pad h g hz,decode_target]

end RangeMode.Patch
