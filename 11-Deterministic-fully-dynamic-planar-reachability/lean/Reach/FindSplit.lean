module
public import Reach.SectorGuard

@[expose] public section

/-! Combine the four traversals. One pivot works for an
opposite-sector pair. Otherwise take the two adjacent-sector
guards. -/
namespace Reach.Brush
open Contours Signs Same Gap Prune Publish
variable {n i j k p x y z a b d : Nat} {A B : List (Nat × Nat)}
  {H : Rel Nat} {pos : Nat → Nat} {l : List Arc} {v w : List Nat}
variable {c : Nat} {r s : Option Hit}

structure Choice where
  a : Nat
  b : Nat
  p : Option Nat
  q : Option Nat

def one (w : Hit) : Choice := ⟨w.left,w.right,some w.source,none⟩

def two (q : Nat) (r s : Option Hit) : Choice :=
  ⟨cut r q,cut s (3*q),rowOf r,rowOf s⟩

def correctChoice (H : Rel Nat) (pos : Nat → Nat) (v : List Nat) (u : Choice) :=
  indexOk v.length u.p ∧ indexOk v.length u.q ∧
  Split (FamilyOn H pos v) v.length (v.length/4) u.a u.b (line H pos v u.p) (line H pos v u.q)

theorem wide_hit {w : Hit} (h : Family (FamilyOn H pos v))
    (g : W H pos v a b c d (some w)) (s : b + v.length/4 ≤ c+1)
    (t : d + v.length/4 ≤ v.length+a+1) : correctChoice H pos v (one w) := by
  obtain ⟨i,e,l,u,z,f,m,r⟩ := record g
  have a : indexOk v.length (some w.source) := by simp [indexOk,← e]
  have b : indexOk v.length none := by simp [indexOk]
  have := r.1
  refine ⟨a,b,as_pivot a,as_pivot b,by dsimp [one]; omega,by dsimp [one]; omega,
    by dsimp [one]; omega,?_⟩
  dsimp only [one]
  rw [← e]
  exact one_pivot_separation h i m r

theorem narrow (l : W H pos v 0 (v.length/4) (2*(v.length/4)) (3*(v.length/4)) none)
    (r : W H pos v (v.length/4) (2*(v.length/4)) (3*(v.length/4)) v.length none) :
    ¬Wide (FamilyOn H pos v) v.length (v.length/4) := by
  rintro ⟨i,x,y,h,(⟨a,b,c⟩|⟨a,b,c⟩),m,t⟩
  · obtain ⟨_,e,_⟩ := l.low _ (allowed_pair i (Nat.zero_le x) a b c m t)
    contradiction
  obtain ⟨_,e,_⟩ := r.low _ (allowed_pair i a b c h m t)
  contradiction

theorem two_hit (h : Family (FamilyOn H pos v))
    (u : ¬Wide (FamilyOn H pos v) v.length (v.length/4))
    (f : W H pos v 0 (v.length/4) (v.length/4) (2*(v.length/4)) r)
    (g : W H pos v (2*(v.length/4)) (3*(v.length/4)) (3*(v.length/4)) v.length s) :
    correctChoice H pos v (two (v.length/4) r s) := by
  obtain ⟨a,b⟩ := get_guard f (by omega)
  obtain ⟨c,d⟩ := get_guard g (by omega)
  have := b.right
  have := d.left
  have := d.right
  exact ⟨a,c,b.pivot,d.pivot,by dsimp [two]; omega,by dsimp [two]; omega,
    by dsimp [two]; omega,guard_separation h u b d⟩

end Reach.Brush
