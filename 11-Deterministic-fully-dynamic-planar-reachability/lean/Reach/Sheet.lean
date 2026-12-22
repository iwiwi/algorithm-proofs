module
public import Reach.EmitOrder

@[expose] public section

/-! A pivot output block keeps only the table of published
intervals, never the search graph or intermediate labels. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

abbrev present (l : List Arc) := plain (graph l)

def Agrees (H : Rel Nat) (pos : Nat → Nat) (v : List Nat) (l : List Arc) :=
  ∀ x y, x ∈ v → y ∈ v → (Path (present l) (pos x) (pos y) ↔ Path H (pos x) (pos y))

def get : List (Nat × Range) → Nat → Range
  | [],_ => none
  | (k,u)::R,x => if k = x then u else get R x

def save (v : List Nat) (f : Nat → Range) : Nat → Range :=
  let terms := v.map (fun x => (x,f x))
  get terms

theorem save_eq (f : Nat → Range) (v : List Nat) (x : Nat) :
    save v f x = if x ∈ v then f x else none := by
  induction v with
  | nil => simp [save,get]
  | cons y v ih =>
    by_cases h : y = x
    · subst y; simp [save,get]
    simp only [save,List.map_cons,get,ite_eq_right h,List.mem_cons,Ne.symm h,false_or] at *
    exact ih

def rangeRows (l : List Arc) (A : List (Nat × Nat)) (n : Nat) :=
  let lo := (backward l A).owner
  let hi := (backward l (down n A)).owner
  fun x => combine n (lo x) (hi x)

def rangeFee (l : List Arc) (A : List (Nat × Nat)) (n : Nat) :=
  rExpense l A + rExpense l (down n A) + 2*A.length

theorem range_bills (l : List Arc) (w : ordered A) (n : Nat) :
    rangeFee l A n ≤ 10*l.length + 6*A.length := by
  have g := (retrieve l w).1
  have a := (retrieve l (down_order w n)).1
  rw [show (down n A).length = A.length from by simp [down]] at a
  unfold rangeFee; omega

theorem range_exact (l : List Arc) (p : Nat) (q : Ordered n v) (pos : Nat → Nat) (x : Nat) :
    let A := targets pos n p v
    Bounds (reaches (present l) A x) (rangeRows l A n x) := by
  have w := sorted_offsets pos p q
  exact spans (retrieve l w).2 (retrieve l (down_order w n)).2 (by
    rintro i m
    obtain ⟨y,t,_,rfl⟩ := hit_targets.mp m
    have := q.valid y t
    unfold offset
    split <;> omega)

def mask (l : List Arc) (pos : Nat → Nat) (p : Nat) (v : List Nat) :=
  let hit := (Sparse.run l (pos p)).seen
  v.filter (fun y => hit (pos y))

theorem mask_iff (g : Agrees H pos v l) (m : p ∈ v) :
    y ∈ mask l pos p v ↔ y ∈ v ∧ Path H (pos p) (pos y) := by
  have eq := (Sparse.checked l (pos p)).2 (pos y)
  simp only [mask,List.mem_filter,eq]
  exact and_congr_right fun z => g _ _ m z

end Reach.Brush
