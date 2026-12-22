module
public import Planar.QChange

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.Credit
open scoped Classical
variable {V D F : Type} {n f h m g r : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V} {d e : D}
  {i j k l : Nat} {u z : Fin g}

namespace Distances
variable (E : A.Distances w δ)
include E

theorem use_yes (v : V) (d : D) : A.Connected (A.Uses w δ v d) := by
  apply E.cell (A.vertex d)
  intro e step uses
  obtain ⟨p,q⟩ := (E.uses ..).mp uses
  exact (E.uses ..).mpr ⟨p,(E.via_step q step).2⟩

theorem use_no (v : V) (d : D) : A.Connected (Neg (A.Uses w δ v d)) := by
  apply E.cell v
  intro e step p q
  apply p
  have t := E.forward e (A.vertex d)
  have l := E.triangle (A.vertex e) (A.vertex d) v
  have r := E.forward d v
  unfold Uses at q ⊢
  omega

end Distances

/-- Consecutive, disjoint nonempty groups in a face listing. -/
structure Blocks (m g : Nat) where
  lo : Fin g → Nat
  hi : Fin g → Nat
  range : ∀ i, lo i ≤ hi i
  bound : ∀ i, hi i < m
  order : ∀ i j, i.val < j.val → hi i < lo j

namespace Blocks

def number (m r : Nat) := (m+r-1)/r

theorem lt_num (pos : 0 < r) (i : Fin (number m r)) : i.val*r < m := by
  have l := (Nat.le_div_iff_mul_le pos).mp (show i.val+1 ≤ (m+r-1)/r from i.isLt)
  rw [Nat.succ_mul] at l
  omega

def build (m r : Nat) (pos : 0 < r) : Blocks m (number m r) where
  lo i := i.val*r
  hi i := min (i.val*r+r-1) (m-1)
  range i := by have := lt_num pos i; omega
  bound i := by have := lt_num pos i; omega
  order i j h := by have d := Nat.mul_le_mul_right r h; rw [Nat.succ_mul] at d; omega

theorem bounded (pos : 0 < r) (limit : m ≤ g*r) : number m r ≤ g := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul]
  omega

variable (B : Blocks m g)

def has (u : Fin g) (i : Nat) := B.lo u ≤ i ∧ i ≤ B.hi u

theorem at_lo (u : Fin g) : B.has u (B.lo u) := ⟨Nat.le_refl _,B.range _⟩
theorem at_hi (u : Fin g) : B.has u (B.hi u) := ⟨B.range _,Nat.le_refl _⟩

theorem valid (p : B.has u i) : i < m := Nat.lt_of_le_of_lt p.2 (B.bound _)

theorem owner (p : B.has u i) (q : B.has z i) : u = z := by
  apply Fin.ext
  have a := B.order u z
  have b := B.order z u
  unfold has at *
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun h => by have := b h; omega
  · exact Nat.le_of_not_gt fun h => by have := a h; omega

theorem after (a : u.val < z.val) (p : B.has u i) (q : B.has z j) : i < j :=
  Nat.lt_of_le_of_lt p.2 (Nat.lt_of_lt_of_le (B.order _ _ a) q.1)

theorem cover (pos : 0 < r) (t : i < m) :
    ∃ u : Fin (number m r), u.val = i/r ∧ (build m r pos).has u i := by
  have low := Nat.div_mul_le_self i r
  have high := Nat.mod_lt i pos
  have k := Nat.mod_add_div i r
  rw [Nat.mul_comm r] at k
  have h : i/r < number m r := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.succ_mul]
    omega
  exact ⟨⟨_,h⟩,rfl,low,by simp only [build]; omega⟩

theorem size (pos : 0 < r) (u : Fin (number m r)) :
    (build m r pos).hi u+1 ≤ (build m r pos).lo u+r := by simp only [build]; omega

variable (L : A.Listing face m) (P : V → Prop)

def meets (u : Fin g) := ∃ i, B.has u i ∧ P (L.point i)

def mixed (u : Fin g) := B.meets L P u ∧ B.meets L (Neg P) u

theorem crossing (ok : A.Valid face) (b : B.mixed L P u) :
    ∃ r, L.number (B.lo u) ≤ r ∧ r < L.number (B.hi u) ∧ A.Cut P (L.dart r) := by
  obtain ⟨⟨i,h,p⟩,j,k,q⟩ := b
  have ne : P (L.point i) ≠ P (L.point j) := fun e => q (Eq.mp e p)
  have between (a b : Nat) (f : B.has u a) (g : B.has u b) (lt : a < b)
      (s : P (L.point a) ≠ P (L.point b)) :
      ∃ r, L.number (B.lo u) ≤ r ∧ r < L.number (B.hi u) ∧ A.Cut P (L.dart r) := by
    obtain ⟨z,l,r,t⟩ := L.crossing ok lt (B.valid g) s
    have low : L.number (B.lo u) ≤ L.number a := by
      rcases Nat.eq_or_lt_of_le f.1 with e|e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (L.strict e (B.valid f))
    have hi : L.number b ≤ L.number (B.hi u) := by
      rcases Nat.eq_or_lt_of_le g.2 with e|e
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (L.strict e (B.bound _))
    exact ⟨z,by omega,by omega,t⟩
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact between i j h k a ne
  · subst i; contradiction
  · exact between j i k h a ne.symm

end Blocks
end Planar.QCircuit.Layout
