module
public import Reach.SparseWire

@[expose] public section

/-! Recompression to an explicitly enumerated sparse graph.
The only inputs to shrink are the two boundary orders, a list
of signed arcs, and the start of a free address interval. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def shrink (c : Frame Nat) (l : List Arc) (a : Nat) :=
  let r := instructions c l
  let d := layout c (field c l)
  links c r a d ++ internal c (dataList r) a

theorem shrink_size (g : Drawn c T E) (h : Cert E (graph l) T) (a) :
    (shrink c l a).length ≤ (dense c l a).length := by
  rw [shrink,dense,Contours.emit,← copies]
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add_right (less (assigned g h) _ _) _

theorem shrink_mem (g : Drawn c T E) (h : Cert E (graph l) T) (a e) :
    e ∈ shrink c l a ↔ e ∈ dense c l a := by
  rw [shrink,dense,Contours.emit,← copies]
  rw [List.mem_append,List.mem_append,link_status (assigned g h)]

theorem produce (g : Drawn c T E) (h : Cert E (graph l) T) (f : ∀ x, T x → x < a) :
    let A := shrink c l a
    A.length ≤ budget (total c) ∧ limited T a (total c) A ∧ Cert E (graph A) T := by
  obtain ⟨w,k,t⟩ := compute g h f
  have e : graph (shrink c l a) = graph (dense c l a) :=
    funext (fun _ => funext (fun _ => propext (shrink_mem g h a _)))
  exact ⟨Nat.le_trans (shrink_size g h a) w,
    fun _ _ _ m => k _ _ _ ((shrink_mem g h _ _).mp m),e.symm ▸ t⟩

theorem from_pieces {I : Type} {P Q : I → Net Nat} {A B : I → PredV Nat} {U : PredV Nat}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet U))
    (privateNodes : Cover Q (fun i => liftSet (B i)) (liftSet U))
    (pieces : ∀ i, Cert (P i) (Q i) U) (keep : ∀ x, T x → U x)
    (f : Nat → Bool) (g : Drawn c T (gauge f (join P))) (input : graph l = gauge f (join Q))
    (free : ∀ x, T x → x < a) :
    let y := shrink c l a
    y.length ≤ budget (total c) ∧ limited T a (total c) y ∧
      Cert (gauge f (join P)) (graph y) T :=
  produce g (input.symm ▸ (((glue physical privateNodes pieces).restrict keep).rebase f)) free

end Reach.Code
