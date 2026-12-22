module
public import Reach.Volume

@[expose] public section

/-! Private names can be indexed by one member of the region and
an offset. Siblings are disjoint. The values of names need not be a
dense allocation of cells in memory. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat}

def addr (B W x : Nat) := B + 12*W*x

theorem apart_boxes {x y : Nat} (h : x < y) (B W : Nat) :
    addr B W x + 12*W ≤ addr B W y := by
  have p := Nat.mul_le_mul_left (12*W) h
  rw [Nat.mul_succ] at p
  unfold addr
  omega

namespace Panel

variable (R)
noncomputable def key := Classical.choose R.page.region.inhabit
noncomputable def start (B W : Nat) := addr B W R.key

theorem key_inside : R.openSet R.key := Classical.choose_spec R.page.region.inhabit

def sandbox (B W t : Nat) :=
  R.openSet t ∨ ∃ x, R.openSet x ∧ addr B W x ≤ t ∧ t < addr B W x + 12*W

theorem physical (t : Nat) (low : t < B) (h : R.sandbox B W t) : R.openSet t := by
  rcases h with x|⟨x,_,a,_⟩
  · exact x
  · unfold addr at a; omega

theorem reserve (B W : Nat) : B ≤ R.start B W := Nat.le_add_right _ _

theorem below (small : R.small B) (W : Nat) (x : Nat) (m : R.term x) :
    x < R.start B W := Nat.lt_of_lt_of_le (small _ (R.contains m)) (R.reserve _ _)

theorem labels {v : Nat} (size : R.count ≤ W) (m : cells (R.entry M (R.start B W)) v) :
    R.sandbox B W v := by
  rcases m with t|⟨l,t⟩
  · exact .inl (R.contains t)
  · exact .inr ⟨_,R.key_inside,l,Nat.lt_of_lt_of_le t
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _)⟩

theorem bounded (small : R.small B) {v : Nat} (t : R.sandbox B W v) :
    v < addr B W B := by
  rcases t with t|⟨x,m,_,t⟩
  · exact Nat.lt_of_lt_of_le (small _ t) (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le t (apart_boxes (small _ m) B W)

end Panel

namespace Union
variable (z : Union R C)
include z

theorem sandbox (i : Bool) {t : Nat} (h : (C i).sandbox B W t) : R.sandbox B W t :=
  h.elim (fun x => .inl ((z.all _).mpr ⟨_,x⟩))
    (fun ⟨v,a,b,c⟩ => .inr ⟨v,(z.all _).mpr ⟨i,a⟩,b,c⟩)

theorem no_alias (small : R.small B) {i j : Bool} {t : Nat}
    (l : (C i).sandbox B W t) (q : (C j).sandbox B W t) : i = j := by
  by_cases low : t < B
  · exact z.disjoint _ _ _ ((C i).physical _ low l) ((C j).physical _ low q)
  obtain ⟨x,m,k,h⟩ := l.resolve_left (fun e => low (z.small small i _ e))
  obtain ⟨y,n,p,s⟩ := q.resolve_left (fun e => low (z.small small j _ e))
  have eq : x = y := by
    rcases Nat.lt_trichotomy x y with a|a|a
    · have := apart_boxes a B W; omega
    · exact a
    · have := apart_boxes a B W; omega
  subst y
  exact z.disjoint _ _ _ m n

theorem small_front (small : R.small B) {x : Nat} (e : front C x) : x < B := by
  obtain ⟨i,a⟩ := e
  exact z.small small i _ ((C i).contains a)

theorem arenas (M : E → Rel Nat) (small : R.small B) (h : ∀ i, (C i).count ≤ W) :
    Space R C M (R.start B W) (fun i => (C i).start B W) := by
  refine ⟨?_,fun i x e => Nat.lt_of_lt_of_le (z.small_front small e) ((C i).reserve _ _),
    R.below small W⟩
  intro i j ne
  have step {i j : Bool} (t : (C i).key < (C j).key) :
      (C i).start B W + 12*(C i).count ≤ (C j).start B W :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h i)) _)
      (apart_boxes t B W)
  rcases Nat.lt_trichotomy (C i).key (C j).key with a|a|a
  · exact .inl (step a)
  · exact False.elim (ne (z.disjoint _ _ _ ((C i).key_inside) (a.symm ▸ (C j).key_inside)))
  · exact .inr (step a)

end Union
end Reach.Tape
