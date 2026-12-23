module

public import Diameter.RingIndex

@[expose] public section

/-!
# Two-way proximity of the representatives of padding vertices
-/

namespace Diameter

open Planar.QCircuit

variable {V D F : Type} {A : Layout V D} {face : D → F} {G : Graph V}
  {W m n k i j : Nat} {x y z : V} {w : D → Int}

def Near (G : Graph V) (W : Nat) (x y : V) (n : Nat) :=
  (∃ c, Walk G x y c ∧ c ≤ (n*W : Nat)) ∧ (∃ c, Walk G y x c ∧ c ≤ (n*W : Nat))

namespace Near

theorem zero (G : Graph V) (W : Nat) (x : V) : Near G W x x 0 :=
  ⟨⟨0,.nil _,by simp⟩,⟨0,.nil _,by simp⟩⟩

theorem symm (p : Near G W x y m) : Near G W y x m := ⟨p.2,p.1⟩

theorem more (p : Near G W x y m) (e : m ≤ n) : Near G W x y n := by
  have t : (m*W : Nat) ≤ n*W := Nat.mul_le_mul_right _ e
  obtain ⟨⟨a,p,l⟩,⟨b,q,r⟩⟩ := p
  exact ⟨⟨_,p,by omega⟩,⟨_,q,by omega⟩⟩

theorem add (p : Near G W x y m) (q : Near G W y z n) : Near G W x z (m+n) := by
  obtain ⟨⟨a,p,l⟩,⟨b,r,t⟩⟩ := p
  obtain ⟨⟨a',q,l'⟩,⟨b',r',t'⟩⟩ := q
  rw [Near,Nat.add_mul]
  exact ⟨⟨_,p.append q,by omega⟩,⟨_,r'.append r,by omega⟩⟩

theorem chain {p : Nat → V} (adj : ∀ i, i < k → Near G W (p i) (p (i+1)) 1)
    (lo : i ≤ j) (hi : j ≤ k) : Near G W (p i) (p j) (j-i) := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero lo;exact zero ..
  | succ j ih =>
    by_cases b : i = j+1
    · subst i; rw [Nat.sub_self];exact zero ..
    rw [show j+1-i = j-i+1 by omega]
    exact (ih (by omega) (by omega)).add (adj j hi)

theorem arc (S : A.Valid face) (width : ∀ d, w d ≤ (W : Int)) (d : D) :
    Near (Multiple.network A w) W (A.vertex d) (A.End d) 1 := by
  rw [Near,Nat.one_mul]
  exact ⟨⟨_,.one ⟨A.rev d,by rw [Layout.End,S.dual],rfl,rfl⟩,width _⟩,
    ⟨_,.one ⟨d,rfl,rfl,rfl⟩,width _⟩⟩

end Near

namespace Padding.Boundary

open CycleRanks

variable {h : Nat} (C : Chart A.next face h) (S : A.Valid face)
    (weight : ∀ d, w d ≤ (W : Int))

def vertex (x : F) (i : Nat) := A.vertex (C.get x (if i < C.len x then i else 0))

def start (x : Coord C.len) := x.i*stride x.depth

def name (x : Coord C.len) : V := vertex C x.face (start C x)

theorem small (x : Coord C.len) : start C x < C.len x.face :=
  (index_iff (C.limit _).1).mp x.fits

theorem here (d : D) : name C (root C d) = A.vertex d := by
  simp [name,root,start,stride,vertex,C.fits,C.left]

theorem wrap (x : F) : vertex C x (C.len x) = vertex C x 0 := by
  simp [vertex]

include S weight

theorem adjacent (x : F) (i : Nat) (p : i < C.len x) :
    Near (Multiple.network A w) W (vertex C x i) (vertex C x (i+1)) 1 := by
  let d := C.get x i
  have q := Near.arc S weight d
  have a : face d = x := (C.right x i p).1
  have b : C.pos d = i := (C.right x i p).2
  have e := C.left (A.next d)
  rw [S.regions.fixed,C.next,a,b] at e
  rw [←Layout.next_vertex S] at q
  rw [vertex,vertex,ite_eq_left p]
  rw [roll] at e
  rw [e]
  exact q

theorem on_ring (x : Coord C.len) :
    Near (Multiple.network A w) W (name C x) (name C x.move) (stride x.depth) := by
  have t := small C x
  have y := small C x.move
  have a : start C x.move = roll (width (C.len x.face) x.depth) x.i*stride x.depth := rfl
  unfold roll at a
  change start C x.move < C.len x.face at y
  split at a
  next e =>
    rw [Nat.succ_mul] at a
    change start C x.move = start C x + stride x.depth at a
    have h := Near.chain (adjacent C S weight x.face) (i:=start C x)
      (j:=start C x.move) (by omega) (by omega)
    exact h.more (by omega)
  next e =>
    rw [Nat.zero_mul] at a
    have len := mt (index_iff (C.limit x.face).1).mpr e
    rw [Nat.succ_mul] at len
    change ¬ start C x + stride x.depth < C.len x.face at len
    have h := Near.chain (adjacent C S weight x.face) (Nat.le_of_lt t) (Nat.le_refl _)
    rw [wrap] at h
    unfold name
    rw [a]
    exact h.more (by omega)

end Padding.Boundary
end Diameter
