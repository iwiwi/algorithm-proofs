module

public import Diameter.RimColors

@[expose] public section

/-!
# Deletion and union of witnesses

A tricolored face seen in two different supersets of a triple is the
same physical face. The three assignments coincide at its three corners,
so it remains tricolored in their union.
-/

namespace Diameter.Polygon.Disk
open Planar.QCircuit

variable {V D F : Type} (B : Disk V D F) {s t : Set} {a b c d : Nat} {u v : F}

def links (s : Set) (a b : Nat) :=
  Live B.m s ∧ a < b ∧
    ∃ d, B.color s (B.A.vertex d) = a ∧ B.color s (B.A.End d) = b

def faces (s : Set) (a b c : Nat) :=
  Live B.m s ∧ ∃ u, u ≠ B.out ∧ Bright B.A B.face (B.color s) u a b c

theorem live_color (S : Live B.m s) {x : V} (h : B.color s x = a) : s a :=
  h ▸ B.selected S x

theorem present (S : Live B.m s) (e : Seen B.A B.face (B.color s) u a) : s a := by
  obtain ⟨d,_,h⟩ := e
  exact B.live_color S h

theorem ends (e : B.links s a b) : s a ∧ a < b ∧ s b := by
  obtain ⟨S,y,d,h,k⟩ := e
  exact ⟨B.live_color S h,y,B.live_color S k⟩

theorem sides (ab : a < b) (bc : b < c) (t : B.faces s a b c) :
    B.links s a b ∧ B.links s b c ∧ B.links s a c := by
  obtain ⟨S,u,ne,x,y,z⟩ := t
  exact ⟨⟨S,ab,visible_neighbors B.S.toValid (B.inside _ ne) x y (by omega)⟩,
         ⟨S,bc,visible_neighbors B.S.toValid (B.inside _ ne) y z (by omega)⟩,
         ⟨S,by omega,visible_neighbors B.S.toValid (B.inside _ ne) x z (by omega)⟩⟩

theorem clip (e : B.links s a b) (sub : ∀ j, t j → s j) (ta : t a) (tb : t b) :
    B.links t a b := by
  obtain ⟨S,lt,d,h,k⟩ := e
  have T : Live B.m t := ⟨fun j hj => S.1 j (sub j hj),a,ta⟩
  exact ⟨T,lt,d,(restrict S T sub (δ:=B.δ) (site:=B.site) (x:=B.A.vertex d) (Eq.mpr (congrArg t h) ta)).trans h,
    (restrict S T sub (δ:=B.δ) (site:=B.site) (x:=B.A.End d) (Eq.mpr (congrArg t k) tb)).trans k⟩

theorem separate (ab : a < b) (bc : b < c) (cd : c < d)
    (ac : B.links s a c) (bd : B.links s b d) : False := by
  have sa := (B.ends ac).1
  have sc := (B.ends ac).2.2
  have sb := (B.ends bd).1
  have sd := (B.ends bd).2.2
  obtain ⟨S,_,e,x,y⟩ := ac
  obtain ⟨_,_,g,h,k⟩ := bd
  let C := cells B.δ B.site S
  let P v := C.color v = a ∨ C.color v = c
  have conn := C.connected B.dist B.draw
  have ord (i) (si : s i) : C.color (B.L.point i) = i := by
    rw [B.sites _ (S.1 _ si)]
    exact B.owns S si
  have left := C.component (P:=P) conn
    (show C.Neighbor B.A a c from ⟨by omega,e,x,y⟩) (ord _ sa) (ord _ sc) (fun _ => id)
  have right := C.component (P:=Layout.Neg P) conn
    (show C.Neighbor B.A b d from ⟨by omega,g,h,k⟩) (ord _ sb) (ord _ sd)
    (by intro v hv; unfold Layout.Neg P; omega)
  exact B.L.separate B.S ab bc cd (S.1 _ sd) left right

theorem restrict_seen (S : Live B.m s) (T : Live B.m t) (sub : ∀ i, t i → s i)
    (e : Seen B.A B.face (B.color s) u a) (ta : t a) :
    Seen B.A B.face (B.color t) u a := by
  obtain ⟨d,hd,h⟩ := e
  exact ⟨d,hd,(restrict S T sub (δ:=B.δ) (site:=B.site) (x:=B.A.vertex d) (Eq.mpr (congrArg t h) ta)).trans h⟩

theorem reduce (S : Live B.m s) (T : Live B.m (three a b c))
    (e : Bright B.A B.face (B.color s) u a b c) :
    Bright B.A B.face (B.color (three a b c)) u a b c := by
  have sub : ∀ i, three a b c i → s i := by
    rintro i (rfl|rfl|rfl)
    · exact B.present S e.1
    · exact B.present S e.2.1
    exact B.present S e.2.2
  exact ⟨B.restrict_seen S T sub e.1 (.inl rfl),
    B.restrict_seen S T sub e.2.1 (.inr (.inl rfl)),
    B.restrict_seen S T sub e.2.2 (.inr (.inr rfl))⟩

theorem same (ab : a < b) (bc : b < c) (S : Live B.m s) (T : Live B.m t)
    (nu : u ≠ B.out) (nv : v ≠ B.out) (e : Bright B.A B.face (B.color s) u a b c)
    (f : Bright B.A B.face (B.color t) v a b c) : u = v := by
  have cm := S.1 _ (B.present S e.2.2)
  have U := three_live ab bc cm
  obtain ⟨_,_,_,sole⟩ := B.unique ab bc cm
  exact (sole u nu (B.reduce S U e)).trans (sole v nv (B.reduce T U f)).symm

theorem unite (ab : a < b) (bc : b < c) (l : B.faces s a b c) (r : B.faces t a b c) :
    B.faces (union s t) a b c := by
  obtain ⟨S,u,nu,e⟩ := l
  obtain ⟨T,v,nv,f⟩ := r
  have eq := B.same ab bc S T nu nv e f
  subst v
  have cm := S.1 _ (B.present S e.2.2)
  have U := three_live ab bc cm
  have tri := (B.tri_iff ab bc cm u nu).mpr (B.reduce S U e)
  have sub {w} (W : Live B.m w) (k : Bright B.A B.face (B.color w) u a b c) :
      ∀ i, three a b c i → w i := by
    rintro i (rfl|rfl|rfl)
    · exact B.present W k.1
    · exact B.present W k.2.1
    exact B.present W k.2.2
  have both (i : Nat) (hi : three a b c i)
      (x : Seen B.A B.face (B.color s) u i) (y : Seen B.A B.face (B.color t) u i) :
      Seen B.A B.face (B.color (union s t)) u i := by
    obtain ⟨d,hd,ed⟩ := x
    obtain ⟨g,hg,eg⟩ := y
    have one : B.color (three a b c) (B.A.vertex d) = i :=
      (restrict S U (sub S e) (δ:=B.δ) (site:=B.site) (x:=B.A.vertex d) (Eq.mpr (congrArg (three a b c) ed) hi)).trans ed
    have two : B.color (three a b c) (B.A.vertex g) = i :=
      (restrict T U (sub T f) (δ:=B.δ) (site:=B.site) (x:=B.A.vertex g) (Eq.mpr (congrArg (three a b c) eg) hi)).trans eg
    have dg := tricolor_one (B.inside _ nu) tri hd hg (by unfold paint; rw [one,two])
    subst g
    exact ⟨d,hd,at_union S T ed eg⟩
  exact ⟨⟨fun i h => h.elim (S.1 i) (T.1 i),a,.inl (B.present S e.1)⟩,
    u,nu,both a (.inl rfl) e.1 f.1,both b (.inr (.inl rfl)) e.2.1 f.2.1,
    both c (.inr (.inr rfl)) e.2.2 f.2.2⟩

end Diameter.Polygon.Disk
