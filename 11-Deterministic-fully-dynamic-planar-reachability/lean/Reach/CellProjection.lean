module
public import Reach.CellAddress

@[expose] public section

/-! Exact codewords, observed arrays and word-by-word physical writes. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}
variable {b : Nat} {S T : State n} {C : Codec n b} {P Q : List Slot} {M N : Mem}

noncomputable def image (C : Codec n b) (S : State n) : Mem :=
  fun a => match (places n)[a/stride n]? with
    | none => 0
    | some j => C.encode (S.page j) (a%stride n)

theorem reflect_image (C : Codec n b) (S : State n) : reflects C S (image C S) := by
  intro j t i h
  have u := unstripe (i:=(places n).idxOf j) h
  simp only [image,spot,u.1,u.2,fetch_index t]

theorem agree_words (r : reflects C S M) (t : reflects C T N)
    (p : P ⊆ places n) (h : S.seen T P) :
    ∀ a ∈ scan n P, M a = N a := by
  intro a m
  obtain ⟨j,v,i,k,rfl⟩ := scan_mem.mp m
  rw [r _ (p v) _ k,t _ (p v) _ k,h _ v]

noncomputable def readAt (C : Codec n b) (S : State n) (P : List Slot) :=
  (scan n P).map (image C S)

theorem read_reflect (r : reflects C S M) (p : P ⊆ places n) :
    (scan n P).map M = readAt C S P :=
  List.map_congr_left (agree_words r (reflect_image C S) p (fun _ _ => rfl))

theorem equivalent (s : S.ok) (t : T.ok) (p : P ⊆ places n)
    (h : readAt C S P = readAt C T P) : S.seen T P := by
  intro j v
  apply C.inject _ _ (S.page_valid s _) (T.page_valid t _)
  intro i g
  have m := List.map_inj_left.mp h _ (scan_mem.mpr ⟨j,v,i,g,rfl⟩)
  rwa [reflect_image C S _ (p v) _ g,reflect_image C T _ (p v) _ g] at m

noncomputable def writeAt (C : Codec n b) (S : State n) (P : List Slot) : Writes :=
  (scan n P).map (fun i => (i,image C S i))

theorem write_length (C : Codec n b) (S : State n) (P : List Slot) :
    (writeAt C S P).length = P.length * stride n := by rw [writeAt,List.length_map,scan_length]

theorem write_eq (C : Codec n b) (p : P ⊆ places n) (h : S.seen T P) :
    writeAt C S P = writeAt C T P :=
  List.map_congr_left (fun a m => Prod.ext rfl
    (agree_words (reflect_image C S) (reflect_image C T) p h a m))

theorem write_legal (C : Codec n b) (s : S.ok) (p : P ⊆ places n) :
    legalWrite b (space n) (writeAt C S P) := by
  intro z t
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp t
  obtain ⟨j,v,i,k,rfl⟩ := scan_mem.mp u
  exact ⟨spot_inside (p v) k,by
    dsimp only; rw [reflect_image C S _ (p v) _ k]
    exact C.small _ (S.page_valid s _) _ k⟩

theorem write_result (C : Codec n b) (S : State n) (M : Mem)
    (off : ∀ j ∈ places n, j ∉ P → ∀ i < stride n, M (spot n j i) = C.encode (S.page j) i) :
    reflects C S (scatter M (writeAt C S P)) := by
  intro j v i h
  rw [←reflect_image C S _ v _ h]
  apply scatter_value
  · intro x t
    obtain ⟨a,_,e⟩ := List.mem_map.mp t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  by_cases m : j ∈ P
  · exact .inr (List.mem_map_of_mem (f:=fun z => (z,image C S z)) (scan_mem.mpr ⟨j,m,i,h,rfl⟩))
  exact .inl ((off _ v m i h).trans (reflect_image C S _ v _ h).symm)

end Reach.Snapshot
