module

public import RangeMode.HardInput

@[expose] public section

/-! A partition is any assignment of a cell label to each position.
A key profile gives the cell labels of its occurrences in order. This
contains at least as much information as the vector of cell counts.
Giving the unordered pair of profiles for every adjacent pair of keys
is stronger than giving the global multiset of profiles. -/
namespace RangeMode.Probe

abbrev Partition := Nat → Nat

def visit (P : Partition) (x : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | pos, y::ys =>
    if y = x then P pos :: visit P x (pos+1) ys else visit P x (pos+1) ys

theorem visit_append (P : Partition) (x i : Nat) (A B : List Nat) :
    visit P x i (A ++ B) = visit P x i A ++ visit P x (i+A.length) B := by
  induction A generalizing i with
  | nil => simp [visit]
  | cons a A ih =>
    simp only [List.cons_append,visit,List.length_cons,ih]
    rw [show i+1+A.length = i+(A.length+1) by omega]
    split <;> simp

theorem visit_nil {P : Partition} {x : Nat} {A : List Nat}
    (hx : x ∉ A) (i : Nat) : visit P x i A = [] := by
  induction A generalizing i with
  | nil => rfl
  | cons a A ih =>
    have he : a ≠ x := fun he => hx (by rw [he]; simp)
    have hn : x ∉ A := fun hm => hx (List.mem_cons_of_mem a hm)
    rw [visit,ite_eq_right he,ih hn]

theorem visit_one (P : Partition) (x i : Nat) (A : List Nat) {a : Nat}
    (hn : A.Nodup) (he : A[a]? = some x) :
    visit P x i A = [P (i+a)] := by
  induction A generalizing i a with
  | nil => simp at he
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := List.nodup_cons.mp hn
    cases a with
    | zero =>
      have h : y = x := by simpa using he
      subst y
      simp [visit,visit_nil hy]
    | succ a =>
      have hh : ys[a]? = some x := by simpa using he
      have hne : y ≠ x := by
        intro h; subst y
        exact hy (List.mem_of_getElem? hh)
      rw [visit,ite_eq_right hne,ih (i+1) hs hh]
      rw [show i+1+a = i+a.succ by omega]

theorem visit_map_eq (P : Partition) (x i : Nat) (l : List Nat) (f g : Nat → Nat)
    (h : ∀ y ∈ l, f y = x ↔ g y = x) :
    visit P x i (l.map f) = visit P x i (l.map g) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,visit,h a List.mem_cons_self,
        ih (i+1) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem block_other {m h x : Nat} (P : Partition) (i : Nat)
    (he : even h ≠ x) (ho : odd h ≠ x) :
    visit P x i (block m m) = visit P x i (block m h) := by
  simp only [block,visit_append,length_first]
  have hf : visit P x i (first m m) = visit P x i (first m h) := by
    apply visit_map_eq; intro y hy
    have hh := Nat.ne_of_lt (List.mem_range.mp hy)
    by_cases ht : y = h
    · subst y; simp [hh,he,ho]
    · simp [hh,ht]
  have hs : visit P x (i+m) (second m m) = visit P x (i+m) (second m h) := by
    apply visit_map_eq; intro y hy
    have hh := Nat.ne_of_lt (List.mem_range.mp hy)
    by_cases ht : y = h
    · subst y; simp [hh,he,ho]
    · simp [hh,ht]
  rw [hf,hs]

theorem normal_pair {m h : Nat} (P : Partition) (i : Nat) (hh : h < m) :
    visit P (even h) i (block m m) = [P (i+h)] ∧
    visit P (odd h) i (block m m) = [P (i+m+h)] := by
  have he : (first m m)[h]? = some (even h) := by
    rw [first,List.getElem?_map,List.getElem?_range hh]
    simp [Nat.ne_of_lt hh]
  have ho : (second m m)[h]? = some (odd h) := by
    rw [second,List.getElem?_map,List.getElem?_range hh]
    simp [Nat.ne_of_lt hh]
  have hx : even h ∉ second m m := by
    intro ha; obtain ⟨j,hj,he'⟩ := in_second.mp ha
    unfold even odd at he'; split at he' <;> omega
  have hy : odd h ∉ first m m := by
    intro ha; obtain ⟨j,hj,he'⟩ := in_first.mp ha
    unfold even odd at he'; split at he' <;> omega
  simp only [block,visit_append,length_first,visit_one P _ i _ (first_nodup _ _) he,
    visit_one P _ (i+m) _ (second_nodup _ _) ho,visit_nil hx,visit_nil hy,
    List.append_nil,List.nil_append, and_self]

theorem reversed_pair {m h : Nat} (P : Partition) (i : Nat) (hh : h < m) :
    visit P (even h) i (block m h) = [P (i+m+h)] ∧
    visit P (odd h) i (block m h) = [P (i+h)] := by
  have he : (second m h)[h]? = some (even h) := by
    rw [second,List.getElem?_map,List.getElem?_range hh]; simp
  have ho : (first m h)[h]? = some (odd h) := by
    rw [first,List.getElem?_map,List.getElem?_range hh]; simp
  have hx : even h ∉ first m h := by
    intro ha; obtain ⟨j,hj,he'⟩ := in_first.mp ha
    unfold even odd at he'; split at he' <;> omega
  have hy : odd h ∉ second m h := by
    intro ha; obtain ⟨j,hj,he'⟩ := in_second.mp ha
    unfold even odd at he'; split at he' <;> omega
  simp only [block,visit_append,length_first,visit_one P _ (i+m) _ (second_nodup _ _) he,
    visit_one P _ i _ (first_nodup _ _) ho,visit_nil hx,visit_nil hy,
    List.append_nil,List.nil_append,and_self]

def profile (P : Partition) (A : List Nat) (j : Nat) :=
  (visit P (even j) 0 A,visit P (odd j) 0 A)

def Same (P : Partition) (A B : List Nat) :=
  ∀ i, profile P A i = profile P B i ∨ profile P A i = (profile P B i).swap

def Skeleton (A : List Nat) := A.map (fun x => x/2)

theorem block_skeleton (m h : Nat) :
    Skeleton (block m h) = List.range m ++ List.range m := by
  simp only [Skeleton,block,first,second,List.map_append,List.map_map]
  have hl : ∀ f : Nat → Nat, (∀ i, f i = i) → (List.range m).map f = List.range m := by
    intro f hf; simp [show f = id by funext i; exact hf i]
  congr 1 <;> apply hl <;> intro i <;> simp only [Function.comp_apply,even,odd] <;> split <;> omega

namespace Layout
variable {z : Layout}

theorem skeleton_same (z : Layout) (h : Nat) : Skeleton z.base = Skeleton (z.data h) := by
  have ht : Skeleton (block z.m z.m) = Skeleton (block z.m h) := by rw [block_skeleton,block_skeleton]
  unfold Skeleton at *
  simp only [base,data,List.map_append, ht]

theorem other_unchanged {h i : Nat} (hi : i ≠ h) (P : Partition) (z : Layout) :
    profile P z.base i = profile P (z.data h) i := by
  have he := fun a => block_other (m := z.m) (h := h) (x := even i) P a
    (by unfold even; omega) (by unfold even odd; omega)
  have ho := fun a => block_other (m := z.m) (h := h) (x := odd i) P a
    (by unfold even odd; omega) (by unfold odd; omega)
  simp only [profile,base,data,visit_append,length_block]
  simp only [he,ho]

theorem profile_at (hz : z.Valid) {h : Nat} (hh : h < z.m) (P : Partition) :
    profile P z.base h = ([P (z.a+h),P (z.half+z.b+h)],
                          [P (z.a+z.m+h),P (z.half+z.b+z.m+h)]) ∧
    profile P (z.data h) h = ([P (z.a+h),P (z.half+z.b+z.m+h)],
                              [P (z.a+z.m+h),P (z.half+z.b+h)]) := by
  have absent : ∀ x < 2*z.m, x ∉ z.left ∧ x ∉ z.middle ∧ x ∉ z.tail := by
    intro x hx
    refine ⟨?_,fun hm => Nat.not_le.mpr hx (middle_large hm),?_⟩
    · simp only [left,mem_fillers]; omega
    · simp only [tail,List.mem_append,mem_fillers,List.mem_replicate]; omega
  obtain ⟨he,hm,ht⟩ := absent (even h) (by unfold even; omega)
  obtain ⟨he',hm',ht'⟩ := absent (odd h) (by unfold odd; omega)
  have hl : z.left.length = z.a := by simp [left]
  have hpos : z.a+2*z.m+z.middle.length = z.half+z.b := by
    have hf := hz.fits
    simp [middle,half]; omega
  simp only [profile,base,data,visit_append,length_block,hl,Nat.zero_add,hpos,visit_nil he,
    visit_nil he',visit_nil hm,visit_nil hm',visit_nil ht,visit_nil ht',
    (normal_pair P _ hh).1,(normal_pair P _ hh).2,(reversed_pair P _ hh).1,(reversed_pair P _ hh).2,
    List.nil_append,List.append_nil,List.cons_append,and_self]

end Layout
end RangeMode.Probe
