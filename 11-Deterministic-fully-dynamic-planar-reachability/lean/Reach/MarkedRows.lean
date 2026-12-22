module
public import Reach.FourScans

@[expose] public section

/-! Remove the targets of both blocks. Remaining coordinates
are kept as sorted subsequences of the original terminal list. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def marks : List Nat → Nat → Bool
  | [] => fun _ => false
  | i::t =>
    let f := marks t
    Search.set f i

theorem marked : marks v x = true ↔ x ∈ v := by
  induction v with
  | nil => simp [marks]
  | cons i v ih => by_cases e : x = i <;> simp [marks,Search.set,e,ih]

def child (v : List Nat) (c d : Block) (side : Nat → Bool) :=
  let used := marks (c.cells ++ d.cells)
  ((List.range v.length).filter (fun i => !used (point v i) && side i)).map (point v)

theorem enum_eq (v : List Nat) : (List.range v.length).map (point v) = v := by
  apply List.ext_getElem (by simp)
  intro i _ h
  rw [List.getElem_map,List.getElem_range,point_eq h]

variable {P Q : Row} {c d' : Block}

theorem called_iff (q : Ordered n v) (u : i < v.length) :
    point v i ∈ pick v (called v P) ↔ P i := by
  rw [picked]
  refine ⟨?_,fun h => ⟨point_mem u,_,u,rfl,h⟩⟩
  rintro ⟨_,j,t,e,h⟩
  exact q.inj _ _ t u e ▸ h

theorem child_eq (q : Ordered n v) (f : Printed H pos n v P c) (g : Printed H pos n v Q d')
    (side : Nat → Bool) (S : Row) (e : ∀ i, side i = true ↔ S i) :
    child v c d' side = pick v (via v P Q S) := by
  classical
  unfold child pick
  dsimp only
  conv => rhs; arg 2; rw [← enum_eq v]
  rw [List.filter_map]
  apply congrArg (List.map (point v))
  apply List.filter_congr
  intro i u
  have m := List.mem_range.mp u
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,marked,List.mem_append,f.members,g.members,called_iff q m,
    e,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,m,rfl,fun l => a (.inl l),fun l => a (.inr l),b⟩
  rintro ⟨j,t,w,b,h,r⟩
  obtain rfl := q.inj _ _ t m w
  exact ⟨fun a => a.elim b h,r⟩

def inner (s : Choice) (i : Nat) := decide (s.a ≤ i ∧ i < s.b)
def outer (s : Choice) (i : Nat) := decide (i < s.a ∨ s.b ≤ i)

theorem inside (s : Choice) (i : Nat) : inner s i = true ↔ Inside s.a s.b i :=
  decide_eq_true_iff

theorem outside (s : Choice) (i : Nat) : outer s i = true ↔ Outside s.a s.b i :=
  decide_eq_true_iff

end Reach.Brush
