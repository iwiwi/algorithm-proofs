module
public import Reach.PageSets

@[expose] public section

/-! Headers, dictionary buckets and interval records, all in a common padded page format. -/
namespace Reach.Snapshot
open Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

inductive Slot
  | head
  | group (i : Nat)
  | cell (i : Address)
  deriving DecidableEq

def places (n : Nat) : List Slot :=
  .head :: ((List.range (bins n)).map Slot.group ++ (complete (tall n)).map Slot.cell)

theorem places_length (n : Nat) : (places n).length = 23 * radius n := by
  have e := complete_size (tall n)
  rw [tree_slots] at e
  simp only [places,List.length_cons,List.length_append,List.length_map,List.length_range,bins]
  omega

theorem head_mem (n : Nat) : Slot.head ∈ places n := .head _

theorem group_mem {i : Nat} : Slot.group i ∈ places n ↔ i < bins n := by
  simp [places]

theorem cell_mem {i : Address} : Slot.cell i ∈ places n ↔ i.length ≤ tall n := by
  simp [places,complete_mem]

abbrev Header (n : Nat) := List (Op n) × Index n

def headerOK (h : Header n) := h.1.length ≤ radius n ∧ h.2.length ≤ bins n

abbrev Page (n : Nat) := Option (Header n) × Option (Dir n) × Option (Record n)

def valid (p : Page n) := someGood headerOK p.1 ∧ someGood dirOK p.2.1 ∧ someGood goodRecord p.2.2

def stride (n : Nat) :=
  (radius n * 4 + bins n * 4 + 1) + (dirWords n + 1 + (nodeWords n + 1))

theorem stride_pos (n : Nat) : 0 < stride n := by unfold stride; omega

theorem header_words {b} (h : n+3 ≤ b) :
    Fits b (radius n * 4 + bins n * 4) (headerOK (n:=n)) := by
  apply (((op_words h).list (by omega) (radius n)).pair (index_words h)).sub
  exact fun _ t => ⟨⟨t.1,fun _ _ => trivial⟩,t.2⟩

theorem page_words {b} (h : n+3 ≤ b) : Fits b (stride n) (valid (n:=n)) :=
  ((header_words h).option (by omega)).pair
    (((dir_words h).option (by omega)).pair ((record_words h).option (by omega)))

namespace State
variable {S T : State n}

noncomputable def page (S : State n) : Slot → Page n
  | .head => (some (S.history,index S.order),none,none)
  | .group j => (none,some (bucket S.order j),none)
  | .cell i => (none,none,some (node S.order S.history i))

theorem page_valid (s : S.ok) (x : Slot) : valid (S.page x) := by
  obtain ⟨_,k,G,a,t,_⟩ := s
  cases x with
  | head => exact ⟨⟨Nat.le_of_lt k,by simp [index]⟩,trivial,trivial⟩
  | group j => exact ⟨trivial,bucket_ok _ j,trivial⟩
  | cell i => exact ⟨trivial,trivial,record_ok t a (Nat.le_of_lt k) i⟩

def seen (S T : State n) (P : List Slot) := ∀ x ∈ P, S.page x = T.page x

noncomputable def look (S : State n) (o : Op n) :=
  (buckets (index S.order) o).map Slot.group

noncomputable def fetch (S : State n) (o : Op n) :=
  open Classical in if S.rebuild o then places n else (repair S.order o).map Slot.cell

noncomputable def patch (S : State n) (o : Op n) :=
  open Classical in if S.rebuild o then places n else Slot.head :: S.fetch o

theorem look_inside (S : State n) (o : Op n) : S.look o ⊆ places n := by
  intro j t
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp t
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact group_mem.mpr (seek_bound ..)

theorem fetch_inside (S : State n) (o : Op n) : S.fetch o ⊆ places n := by
  unfold fetch
  split
  · exact fun _ x => x
  intro x t
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
  exact cell_mem.mpr (repair_mem.mp m).2

theorem patch_inside (S : State n) (o : Op n) : S.patch o ⊆ places n := by
  unfold patch
  split
  · exact fun _ x => x
  intro x t
  rcases List.mem_cons.mp t with rfl|m
  · exact head_mem _
  exact fetch_inside S o m

end State

end Reach.Snapshot
