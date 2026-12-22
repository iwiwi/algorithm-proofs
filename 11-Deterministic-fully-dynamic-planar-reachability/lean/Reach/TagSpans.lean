module
public import Reach.TaggedArcs

@[expose] public section

/-! Compute lifted extrema for every source in a constant
number of marked traversals per list. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def keyList (pos : Nat → Nat) (n : Nat) (b : Bool) :=
  (List.range n).map (fun i => (i,key (pos i,b)))

theorem key_order (pos n b) : ordered (keyList pos n b) := by
  unfold ordered keyList
  rw [List.pairwise_map]
  exact List.pairwise_le_range

theorem key_reach :
    reaches (present (doubled l)) (keyList pos n b) (key s) i ↔
    Extract.hits (graph l) s pos n b i := by
  simp only [reaches,keyList,List.mem_map,List.mem_range,Prod.mk.injEq]
  exact ⟨fun ⟨_,⟨_,u,rfl,rfl⟩,q⟩ => ⟨u,tagged.mp q⟩,
    fun ⟨u,q⟩ => ⟨_,⟨i,u,rfl,rfl⟩,tagged.mpr q⟩⟩

def boxes (l : List Arc) (pos : Nat → Nat) (n : Nat) :=
  let g := doubled l
  let f := rangeRows g (keyList pos n false) n
  let h := rangeRows g (keyList pos n true) n
  fun x (b : Bool) => if b then h (key (x,false)) else f (key (x,false))

theorem bounds (l pos n x b) :
    Bounds (Extract.hits (graph l) (x,false) pos n b) (boxes l pos n x b) := by
  have w := key_order pos n b
  have r := spans (x:=key (x,false)) (retrieve (doubled l) w).2
    (retrieve (doubled l) (down_order w n)).2
    (fun _ m => Nat.le_of_lt (key_reach.mp m).1)
  rw [show Extract.hits (graph l) (x,false) pos n b =
      reaches (present (doubled l)) (keyList pos n b) (key (x,false)) from
    funext (fun i => propext key_reach.symm)]
  cases b <;> exact r

theorem unique {D : Row} {p q : Range} (a : Bounds D p) (b : Bounds D q) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some u => exact (a u.1 b.1).elim
  | some u =>
    cases q with
    | none => exact (b u.1 a.1).elim
    | some w =>
      exact congrArg some (Prod.ext
        (Nat.le_antisymm (a.2.2 _ b.1).1 (b.2.2 _ a.1).1)
        (Nat.le_antisymm (b.2.2 _ a.2.1).2 (a.2.2 _ b.2.1).2))

theorem limits_eq (l) (c : Frame Nat) (u) (v : List Nat) (x b) :
    boxes l (localPos (c.port u) v) v.length x b =
    limitsOf c (graph l) u v x b := unique (bounds _ _ _ _ _) (bound_spec _ _ _ _ _ _)

end Reach.Code
