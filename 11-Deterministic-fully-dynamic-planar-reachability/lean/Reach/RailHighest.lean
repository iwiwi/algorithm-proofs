module
public import Reach.RailFront

@[expose] public section

/-! The frontier meets each ascending chain at exactly its highest light class. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq F]
  {B : List Nat} {a h m l : Nat} {f : Signal Nat} {D : PredV (Dart (Rail E))}

def closedAt (v : V → Nat) (S T B a b) (x : V) (k : Nat) :=
  light S T B a b k (idAt v S T k x)

abbrev Seat (S T a b h B) :=
  {z : Nat × Nat // z.1 ≤ h ∧ z.2 ∈ front S T a b h B z.1}

def portion (v : V → Nat) (S T a b h B) (w : Seat S T a b h B) :=
  cell v S T w.val.1 w.val.2

theorem highest {C : Nat → Prop} (s : C 0) (h : Nat) :
    ∃ k ≤ h, C k ∧ (k = h ∨ ¬C (k+1)) := by
  induction h with
  | zero => exact ⟨0,Nat.le_refl _,s,.inl rfl⟩
  | succ h ih =>
    by_cases q : C (h+1)
    · exact ⟨_,Nat.le_refl _,q,.inl rfl⟩
    obtain ⟨k,t,u,m⟩ := ih
    refine ⟨k,Nat.le_succ_of_le t,u,.inr ?_⟩
    rcases m with rfl|m
    · exact q
    exact m

namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem child_id (x : V) (k : Nat) :
    idAt v S T k x ∈ children S T (k+1) (idAt v S T (k+1) x) := by
  rw [children,ite_eq_right (Nat.succ_ne_zero _)]
  exact g.depends.mpr ⟨x,rfl,rfl⟩

variable (q : Ready S T n) (ok : Legal S T B)
include q ok

theorem front_at (x : V) : idAt v S T k x ∈ front S T a b h B k ↔
    closedAt v S T B a b x k ∧ (k = h ∨ ¬ closedAt v S T B a b x (k+1)) := by
  rw [front_iff,and_comm]
  apply and_congr_right
  intro _
  rw [candidates]
  split
  · rename_i l
    exact iff_of_true (g.key.mpr ⟨x,rfl⟩) (.inl l)
  rename_i l
  rw [unique_mem,List.mem_flatMap,or_iff_right l]
  constructor
  · rintro ⟨i,u,t⟩
    have y := g.unique_parent (child_dep t) (child_dep (g.child_id x k))
    subst i
    exact ((q.heavy_iff ok k).mp u).2
  intro c
  exact ⟨_,(q.heavy_iff ok k).mpr ⟨g.key.mpr ⟨x,rfl⟩,c⟩,g.child_id x k⟩

theorem lower (x : V) (t : m ≤ l) (c : closedAt v S T B a b x l) :
    closedAt v S T B a b x m := by
  induction l with
  | zero => exact (show m=0 by omega) ▸ c
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le t with rfl|t
    · exact c
    have w := q.light_child ok (g.child_id x l) c
    rw [Nat.add_sub_cancel] at w
    exact ih (Nat.le_of_lt_succ t) w

theorem seated (s : 6 ≤ a) (b h) (x : V) :
    ∃ w : Seat S T a b h B, portion v S T a b h B w x = true := by
  have c : closedAt v S T B a b x 0 := q.star s (g.key.mpr ⟨x,rfl⟩)
  obtain ⟨k,l,m⟩ := highest c h
  exact ⟨⟨(k,_),l,(g.front_at q ok x).mpr m⟩,at_cell.mpr rfl⟩

theorem conflict {w u : Seat S T a b h B} (x : V)
    (m : portion v S T a b h B w x = true) (t : portion v S T a b h B u x = true) :
    w=u := by
  obtain ⟨⟨k,i⟩,l,r⟩ := w
  obtain ⟨⟨j,o⟩,p,d⟩ := u
  have e : idAt v S T k x = i := at_cell.mp m
  have f : idAt v S T j x = o := at_cell.mp t
  subst i; subst o
  obtain ⟨r₁,r₂⟩ := (g.front_at q ok x).mp r
  obtain ⟨d₁,d₂⟩ := (g.front_at q ok x).mp d
  have z1 : k = j := by
    change k ≤ h at l
    change j ≤ h at p
    rcases Nat.lt_trichotomy k j with u|u|u
    · exact False.elim ((r₂.resolve_left (by omega)) (g.lower q ok x u d₁))
    · exact u
    exact False.elim ((d₂.resolve_left (by omega)) (g.lower q ok x u r₁))
  subst j; rfl
end Base

end Reach.Rails
