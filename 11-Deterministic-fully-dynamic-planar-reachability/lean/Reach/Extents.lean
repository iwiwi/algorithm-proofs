module
public import Reach.Priorities
public import Reach.Recursive

@[expose] public section

/-! One backward traversal for each extremum, using the same
physical targets in opposite orders. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}

def reaches (E : Rel Nat) (A : List (Nat × Nat)) (x i : Nat) : Prop :=
  ∃ v, (i,v) ∈ A ∧ Path E x v

theorem reaches_iff : reaches H A x i ↔ leads (rev H) A i x :=
  ⟨fun ⟨v,m,t⟩ => ⟨v,m,turn t⟩,fun ⟨v,m,t⟩ => ⟨v,m,turn t⟩⟩

def down (n : Nat) (A : List (Nat × Nat)) :=
  A.reverse.map (fun p => (n-p.1,p.2))

theorem down_order (q : ordered A) (n : Nat) : ordered (down n A) := by
  unfold ordered down
  rw [List.pairwise_map,List.pairwise_reverse]
  exact q.imp fun h => Nat.sub_le_sub_left h _

theorem down_eq :
    reaches H (down n A) x i ↔ ∃ j, reaches H A x j ∧ i = n-j := by
  simp only [reaches,down,List.mem_map,List.mem_reverse,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨⟨j,v⟩,m,e,r⟩,t⟩
    dsimp only at r
    exact ⟨j,⟨v,m,r.symm ▸ t⟩,e.symm⟩
  rintro ⟨j,⟨v,m,t⟩,rfl⟩
  exact ⟨_,⟨_,m,rfl,rfl⟩,t⟩

def combine (n : Nat) (low high : Option Nat) : Range :=
  match low,high with
  | some a,some b => some (a,n-b)
  | _,_ => none

theorem spans {f g : Nat → Option Nat} (lo : First (rev H) A f)
    (hi : First (rev H) (down n A) g)
    (small : ∀ i, reaches H A x i → i ≤ n) :
    Bounds (reaches H A x) (combine n (f x) (g x)) := by
  by_cases q : ∃ i, reaches H A x i
  · obtain ⟨i,m⟩ := q
    obtain ⟨a,_,u⟩ := lo.2 _ _ (reaches_iff.mp m)
    obtain ⟨b,_,t⟩ := hi.2 _ _ (reaches_iff.mp (down_eq.mpr ⟨i,m,rfl⟩))
    obtain ⟨la,d⟩ := lo.exact.mp u
    obtain ⟨lb,w⟩ := hi.exact.mp t
    obtain ⟨j,z,rfl⟩ := down_eq.mp (reaches_iff.mpr lb)
    have k := small j z
    rw [u,t,combine,Nat.sub_sub_self k]
    refine ⟨reaches_iff.mpr la,z,fun y s => ⟨d _ (reaches_iff.mp s),?_⟩⟩
    have := w _ (reaches_iff.mp (down_eq.mpr ⟨y,s,rfl⟩))
    have := small y s
    omega
  have e : f x = none := by
    cases o : f x with
    | none => rfl
    | some j => exact (q ⟨_,reaches_iff.mpr (lo.1 _ _ o)⟩).elim
  rw [e]
  change Bounds _ none
  exact fun i t => q ⟨_,t⟩

end Reach.Brush
