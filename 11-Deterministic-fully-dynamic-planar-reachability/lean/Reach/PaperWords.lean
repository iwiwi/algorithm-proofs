module
public import Reach.MeshRun

@[expose] public section

/-! Bounds on every finite record solely in terms of the ambient terminal list. They do not refer to any name in the incoming emulator. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

open Word

variable {B : Nat}

theorem range_valid {r : Publish.Range} {P : Row} (d : 1 < B)
    (h : Bounds P r) (u : ∀ j, P j → j < B) : valid B (put r) := by
  rw [valid_opt d]
  intro a e
  subst r
  exact ⟨u _ h.1,u _ h.2.1⟩

theorem list_valid (q : Ordered n v) (d : 1 < B) (k : n < B) :
    valid B (put v) :=
  (valid_list d).mpr fun _ m => Nat.lt_trans (q.valid _ m) k

theorem bundle_valid {o : Same.Block} (q : Ordered n v) (d : 1 < B) (k : n < B)
    (j : Ordered n o.cells) (p : o.pole < B) (s : ∀ x, valid B (put (o.row x))) :
    valid B (put (bundle v o)) := by
  refine ⟨list_valid j d k,p,(valid_list d).mpr ?_⟩
  intro b m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  exact ⟨Nat.lt_trans (q.valid _ u) k,s _⟩

theorem emit_valid {i : Option Nat} (q : Ordered n v) (d : 1 < B) (k : n < B)
    (g : Agrees H pos v l) (z : indexOk v.length i) :
    valid B (put (bundle v (emit l pos n v i))) := by
  cases i with
  | none =>
    exact bundle_valid q d k ⟨by simp [Brush.emit],by simp [Brush.emit]⟩
      (Nat.lt_trans (by decide : 0<1) d) (fun _ => (valid_opt d).mpr (by simp [Brush.emit]))
  | some i =>
    have m := point_mem (z i rfl)
    exact bundle_valid q d k (mask_order q _ _ _) (Nat.lt_trans (q.valid _ m) k)
      (fun _ => range_valid d (draft_exact g q m _) (fun _ r => Nat.lt_trans (seen_small q m _ r) k))

theorem stage_valid (h : Family (Real H pos n)) (a : Correct n H pos t) (d : 1 < B)
    (k : n < B) {z : Bundle} (m : z ∈ (process n pos t).1) : valid B (put z) := by
  rw [process] at m
  split at m
  · obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp g
    apply bundle_valid a.1 d k
    · refine ⟨?_,by simp [Brush.single]⟩
      intro y p
      obtain rfl := List.mem_singleton.mp p
      exact a.1.valid _ u
    · exact Nat.lt_trans (a.1.valid _ u) k
    intro y
    obtain w|w := (single_ok a.2 u y).2 <;> rw [w,valid_opt d]
    · simp
    intro p e
    cases e
    exact ⟨by exact Nat.lt_trans (by decide) d,by exact Nat.lt_trans (by decide) d⟩
  obtain ⟨p,q,_⟩ := balanced h a.2 a.1
  rcases List.mem_cons.mp m with rfl|m
  · exact emit_valid a.1 d k a.2 p
  obtain rfl := List.mem_singleton.mp m
  exact emit_valid a.1 d k a.2 q

theorem paper_valid (h : Family (Real H pos n)) (a : Correct n H pos t) (d : 1 < B)
    (k : n < B) {z : Bundle} (m : z ∈ paper n pos t j) : valid B (put z) := by
  obtain ⟨i,_,w⟩ := List.mem_flatMap.mp m
  obtain ⟨r,u,l⟩ := List.mem_flatMap.mp w
  exact stage_valid h ((live h a i).clean r u).1 d k l

end Reach.Sweeps
