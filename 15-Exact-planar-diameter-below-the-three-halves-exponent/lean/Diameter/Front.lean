module

public import Diameter.BoundarySum

@[expose] public section

/-!
# Filling from the closing edge

For a chord with active sites on both sides, the exterior contribution
is zero. The outside witness forces a second witness. Two distinct
witnesses on the same side would cross or repeat a triple.
-/

namespace Diameter.Polygon.Disk
open Planar.QCircuit
open scoped Classical

variable {V D F : Type} (B : Disk V D F) {s : Set} {a b k j : Nat} {u v : F}

theorem out_left (S : Live B.m s) (ab : a < b) (ka : k < a)
    (nu : u ≠ B.out) (nv : v ≠ B.out) (ne : v ≠ u)
    (x : Bright B.A B.face (B.color s) u a b k)
    (y : Bright B.A B.face (B.color s) v a b j)
    (ja : j < a) : False := by
  have one : B.faces s k a b := ⟨S,u,nu,x.2.2,x.1,x.2.1⟩
  have two : B.faces s j a b := ⟨S,v,nv,y.2.2,y.1,y.2.1⟩
  obtain ⟨l,_,r⟩ := B.sides ka ab one
  obtain ⟨p,_,q⟩ := B.sides ja ab two
  rcases Nat.lt_trichotomy k j with t|t|t
  · exact B.separate t ja ab l q
  · subst j
    exact ne (B.same ka ab S S nv nu ⟨y.2.2,y.1,y.2.1⟩ ⟨x.2.2,x.1,x.2.1⟩)
  exact B.separate t ka ab p r

theorem outside (S : Live B.m s) (ab : a < b)
    (nu : u ≠ B.out) (nv : v ≠ B.out) (ne : v ≠ u)
    (x : Bright B.A B.face (B.color s) u a b k)
    (y : Bright B.A B.face (B.color s) v a b j)
    (old : k < a ∨ b < k) (alt : j < a ∨ b < j) : False := by
  have cross {c d : Nat} (ca : c < a) (bd : b < d) (l : B.faces s c a b)
      (r : B.faces s a b d) : False :=
    B.separate ca ab bd (B.sides ca ab l).2.2 (B.sides ab bd r).2.2
  rcases old with h|h <;> rcases alt with t|t
  · exact B.out_left S ab h nu nv ne x y t
  · exact cross h t ⟨S,u,nu,x.2.2,x.1,x.2.1⟩ ⟨S,v,nv,y⟩
  · exact cross t h ⟨S,v,nv,y.2.2,y.1,y.2.1⟩ ⟨S,u,nu,x⟩
  obtain ⟨_,l,r⟩ := B.sides ab h ⟨S,u,nu,x⟩
  obtain ⟨_,p,q⟩ := B.sides ab t ⟨S,v,nv,y⟩
  rcases Nat.lt_trichotomy k j with o|o|o
  · exact B.separate ab h o r p
  · subst j; exact ne (B.same ab h S S nv nu y x)
  exact B.separate ab t o q l

theorem front (W : Within B.m s) (sa : s a) (sb : s b)
    (mid : ∃ i, a < i ∧ i < b ∧ s i) (back : Backed B.faces s a b) :
    ∃ i, a < i ∧ i < b ∧ B.faces s a i b := by
  have S : Live B.m s := ⟨W,a,sa⟩
  have ab : a < b := by obtain ⟨i,_,_,_⟩ := mid; omega
  have rim := B.at_rim S sa sb mid
  by_cases bounds : ∀ i, s i → a ≤ i ∧ i ≤ b
  · rw [ite_eq_left bounds] at rim
    obtain ⟨v,nv,hit⟩ := B.another s a b B.out (by omega)
    obtain ⟨j,ja,jb,y⟩ := (B.score_hit ab nv).mp hit
    have := bounds _ (B.present S y.2.2)
    exact ⟨j,by omega,by omega,S,v,nv,y.1,y.2.2,y.2.1⟩
  rw [ite_eq_right bounds] at rim
  have old : ∃ u k, u ≠ B.out ∧ (k < a ∨ b < k) ∧ Bright B.A B.face (B.color s) u a b k := by
    rcases back with no|⟨i,ia,_,u,nu,h⟩|⟨i,bi,_,u,nu,h⟩
    · contradiction
    · exact ⟨u,i,nu,.inl ia,h.2.1,h.2.2,h.1⟩
    exact ⟨u,i,nu,.inr bi,h⟩
  obtain ⟨u,k,nu,out,x⟩ := old
  obtain ⟨v,ne,hit⟩ := B.another s a b u
    ((B.score_hit ab nu).mpr ⟨k,by omega,by omega,x⟩)
  have nv : v ≠ B.out := fun eq => hit (eq ▸ rim)
  obtain ⟨j,ja,jb,y⟩ := (B.score_hit ab nv).mp hit
  have : ¬(j < a ∨ b < j) := B.outside S ab nu nv ne x y out
  exact ⟨j,by omega,by omega,S,v,nv,y.1,y.2.2,y.2.1⟩

theorem complex : Complex B.m B.links B.faces where
  ends := B.ends
  sides := B.sides
  clip := B.clip
  join := B.unite
  separate := B.separate
  rim := B.rim_pair
  front := B.front

end Diameter.Polygon.Disk
