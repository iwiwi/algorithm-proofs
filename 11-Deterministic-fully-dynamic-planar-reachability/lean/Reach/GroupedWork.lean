module
public import Reach.WheelComponent

@[expose] public section

/-! Total cost of a RAM routine applied to each nonempty bucket, excluding empty keys without scanning the numerical key range. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}

def keys (E : List (Nat × X)) := uniques (E.map Prod.fst)
theorem mem_keys {E : List (Nat × X)} : x ∈ keys E ↔ ∃ y, (x,y) ∈ E := by
  rw [keys,unique_mem,List.mem_map]; grind

theorem keys_size (E : List (Nat × X)) : (keys E).length ≤ E.length := by
  simpa [keys] using unique_le (E.map Prod.fst)

def widths (E : List (Nat × X)) (x : Nat) := ((group E).bucket x).length

theorem widths_add (a : Nat × X) (E : List (Nat × X)) (x : Nat) :
    widths (a::E) x = if a.1=x then widths E x + 1 else widths E x := by
  simp only [widths,bucket_group,List.length_reverse,outgoing,List.length_map]
  by_cases h : a.1=x <;> simp [h]

theorem widths_diff (a : Nat × X) (E : List (Nat × X)) {L : List Nat} (h : L.Nodup) :
    (L.map (widths (a::E))).sum =
      (L.map (widths E)).sum + if a.1 ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x l ih =>
    obtain ⟨m,j⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih j,widths_add]
    by_cases g : a.1=x
    · simp [g,m]; omega
    simp [g]; omega

theorem widths_total (E : List (Nat × X)) {L : List Nat} (h : L.Nodup) :
    (L.map (widths E)).sum ≤ E.length := by
  induction E with
  | nil =>
    clear h
    induction L with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,show widths ([] : List (Nat × X)) x = 0 by
        simp [widths,bucket_group,outgoing],Nat.zero_add]
      exact ih
  | cons a E ih => rw [widths_diff a E h,List.length_cons]; split <;> omega

theorem widths_bill (E : List (Nat × X)) : tally (widths E) (keys E) ≤ 2 * E.length := by
  have h := widths_total E (L:=keys E) (unique_nodup _)
  have := keys_size E
  unfold tally
  omega

def batch (E : List (Nat × X)) (op : Nat → List X → Y) :=
  table ((keys E).map fun x => (x,op x ((group E).bucket x)))

theorem batch_get {E : List (Nat × X)} (op : Nat → List X → Y) (h : x ∈ keys E) :
    (batch E op).get x = some (op x ((group E).bucket x)) := by
  apply table_unique
  intro y
  rw [List.mem_map]
  exact ⟨fun ⟨k,_,e⟩ => by cases e; rfl,fun e => ⟨x,h,Prod.ext rfl e⟩⟩

end Reach.Alg
