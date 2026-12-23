module

public import Diameter.TinyMap

@[expose] public section

/-!
# A price bound along a connected padded piece

A starting point of height zero suffices, even when there is no path
confined to genuine vertices.
-/

namespace Diameter

open Planar.QCircuit Multiple Opening

theorem Walk.units {V : Type} {G : Graph V} {x y : V} {a : Int} {n : Nat}
    (p : Walk G x y a) (I : Index V n) (w : V → Nat) (start : w x = 0)
    (step : ∀ u v d, G u v d → w v ≤ w u+1) : w y < n := by
  let P (v : V) (_ : Int) := ∃ xs : List V, xs.Nodup ∧ v ∈ xs ∧
    ∀ y ∈ xs, w y < xs.length
  have t : P y a := by
    apply p.snoc_induction P
    · exact ⟨[x],by simp,by simp,by simp [start]⟩
    rintro u v c d ⟨xs,nd,m,h⟩ e
    by_cases r : v ∈ xs
    · exact ⟨xs,nd,r,h⟩
    refine ⟨v::xs,List.nodup_cons.mpr ⟨r,nd⟩,.head _,?_⟩
    intro b q
    rw [List.length_cons]
    rcases List.mem_cons.mp q with rfl|s
    · have := step _ _ _ e
      have := h _ m
      omega
    exact Nat.lt_succ_of_lt (h _ s)
  obtain ⟨xs,nd,m,h⟩ := t
  have l := le_subset (ys:=I.list) nd (fun {_} _ => I.all _)
  rw [I.length] at l
  exact Nat.lt_of_lt_of_le (h _ m) l

namespace Tiny

variable {X Y : Type} {A : Layout X Y} {W z : Nat}
  {o : Origin A} {ht : X → Nat} {u : Patch A}
  {x y : o.Point}

def radius (z W : Nat) := 6*z*z*W

variable (grade : Graded o W ht) (small : u.p.h ≤ z)
include grade small

theorem height (i : Live o u) (y : u.p.V) : ht (u.point y) < z := by
  obtain ⟨_,p⟩ := reachable u.p.G.toValid (o.w ∘ u.dart) i.val y
  apply Nat.lt_of_lt_of_le _ (Nat.le_trans u.p.vertices small)
  apply p.units u.p.G.vertices (ht ∘ u.point) (grade.real _ i.property)
  rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
  have e := grade.rise (A.rev (u.dart d))
  rw [←u.sits.rev,Layout.End,←u.sits.rev,u.p.G.dual] at e
  simp only [Function.comp_apply,Layout.End,u.sits.head]
  exact e

theorem nearby (a : u.inside x.val) (b : u.inside y.val) :
    ∃ d, internal o u x y d ∧ d ≤ (radius z W : Int) := by
  obtain ⟨i,rfl⟩ := Live.full _ a
  obtain ⟨j,rfl⟩ := Live.full _ b
  obtain ⟨_,w⟩ := reachable u.p.G.toValid (o.w ∘ u.dart) i.val j.val
  have limit : ∀ x y c, graph o u x y c → c ≤ (6*z*W : Nat) := by
    rintro _ _ _ ⟨d,rfl,rfl,rfl⟩
    apply Int.le_trans (grade.cap (u.dart d))
    have l := height grade small i (u.p.A.vertex d)
    have r := height grade small i (u.p.A.vertex (u.p.A.rev d))
    rw [u.sits.head] at l r
    rw [u.sits.rev] at r
    unfold Layout.End
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨c,v,le⟩ := Walk.bounded (G:=graph o u) w u.p.G.vertices limit
  refine ⟨_,(present ..).mpr v,Int.le_trans le (Int.ofNat_le.mpr ?_)⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans u.p.vertices small))
  unfold radius
  exact Nat.le_of_eq (by ac_rfl)

end Tiny
end Diameter
