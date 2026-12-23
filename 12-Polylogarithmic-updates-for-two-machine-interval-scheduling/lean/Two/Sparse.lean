module

public import Two.Width

@[expose] public section

namespace Two

namespace Keys

def down (s : Keys) := s.list.reverse

@[simp] theorem mem_down (s : Keys) (x : Int) : x ∈ s.down ↔ x ∈ s := List.mem_reverse

@[simp] theorem down_size (s : Keys) : s.down.length = s.size := List.length_reverse

theorem down_sorted (s : Keys) : s.down.Pairwise (fun x y => y < x) :=
  List.pairwise_reverse.mpr s.sorted

theorem down_eq {l : List Int} {s : Keys} (sort : l.Pairwise (fun x y => y < x))
    (e : ∀ x, x ∈ l ↔ x ∈ s) : l = s.down := by
  have a := unique (l:=l.reverse) (List.pairwise_reverse.mpr sort) s.sorted
    (by simp [e])
  simpa [down] using congrArg List.reverse a

def keep (s : Keys) (p : Int → Bool) : Keys :=
  ⟨s.list.filter p, s.sorted.sublist List.filter_sublist⟩

@[simp] theorem mem_keep (s : Keys) (p : Int → Bool) (x : Int) :
    x ∈ s.keep p ↔ x ∈ s ∧ p x = true := List.mem_filter

def below (s : Keys) (x : Int) := s.keep (fun z => decide (z < x))
def above (s : Keys) (x : Int) := s.keep (fun z => decide (x < z))
def between (s : Keys) (a b : Int) := s.keep (fun z => decide (a < z ∧ z ≤ b))

@[simp] theorem mem_below (s : Keys) (x z : Int) :
    z ∈ s.below x ↔ z ∈ s ∧ z < x := by simp [below]

@[simp] theorem mem_above (s : Keys) (x z : Int) :
    z ∈ s.above x ↔ z ∈ s ∧ x < z := by simp [above]

@[simp] theorem mem_between (s : Keys) (a b z : Int) :
    z ∈ s.between a b ↔ z ∈ s ∧ a < z ∧ z ≤ b := by simp [between]

end Keys
end Two
