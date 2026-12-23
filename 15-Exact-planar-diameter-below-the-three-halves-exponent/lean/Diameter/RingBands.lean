module

public import Diameter.RingPosition

@[expose] public section

namespace Diameter.Padding

open Planar.QCircuit CycleRanks

variable {D V F : Type} {A : Layout V D} {face : D → F} {h n f m k : Nat}

namespace Boundary

variable (C : Chart A.next face h)

theorem length_two (S : A.Valid face) (loopless : A.Loopless) (x : F) : 2 ≤ C.len x := by
  obtain ⟨d,rfl⟩ := S.regions.full x
  have p := C.fits d
  have q := C.fits (A.next d)
  rw [S.regions.fixed] at q
  apply Nat.le_of_not_gt
  intro e
  have a := C.left (A.next d)
  rw [S.regions.fixed,show C.pos (A.next d) = C.pos d by omega,C.left] at a
  have b := congrArg A.vertex a
  rw [Layout.next_vertex S] at b
  exact loopless _ b

abbrev Place := Station D (Ring C.len)

def root (d : D) : Coord C.len :=
  ⟨face d,0,C.pos d,Nat.zero_le _,by rw [width_zero _ (C.limit _).1];exact C.fits _⟩

def coord : Place C → Coord C.len
  | .inl d => root C d
  | .inr r => r.val

def atPos (x : Coord C.len) : Place C :=
  if q : 0 < x.depth then .inr ⟨x,q⟩ else .inl (C.get x.face x.i)

theorem left (i : Place C) : atPos C (coord C i) = i := by
  cases i with
  | inl d => simp [atPos,coord,root,C.left]
  | inr r => simp [atPos,coord,r.property]

theorem right (x : Coord C.len) : coord C (atPos C x) = x := by
  rw [atPos]
  split
  · rfl
  next e =>
    have z : x.depth = 0 := by omega
    have m := x.fits
    rw [z,width_zero _ (C.limit _).1] at m
    have p := C.right _ _ m
    exact Coord.eq p.1 z.symm p.2

def move (x : Place C) : Place C := atPos C (coord C x).move

theorem moves (x : Place C) : coord C (move C x) = (coord C x).move := right ..

theorem one (x y : Place C) (eq : move C x = move C y) : x = y := by
  have h := congrArg (coord C) eq
  rw [moves,moves] at h
  rw [←left C x,←left C y,Coord.move_one _ _ h]

def bands (pre : Place C → Place C) : Bands D (Ring C.len) F :=
  ⟨move C,pre,Coord.moveR,fun x => (coord C x).parent,
    fun x => (coord C x).turn,fun y => atPos C (Coord.tail y),fun x => (coord C x).depth⟩

theorem old (S : A.Valid face) (d : D) : move C (.inl d) = .inl (A.next d) := by
  have e : (coord C (.inl d)).move = coord C (.inl (A.next d)) := by
    refine Coord.eq ?_ rfl ?_
    · exact (S.regions.fixed d).symm
    change roll (width (C.len (face d)) 0) (C.pos d) = C.pos (A.next d)
    rw [width_zero _ (C.limit _).1,C.next]
  rw [move,e,left]

theorem outer (r : Ring C.len) : move C (.inr r) = .inr (Coord.moveR r) := by
  change atPos C (Coord.moveR r).val = _
  rw [atPos,dite_eq_left (Coord.moveR r).property]

theorem sound (S : A.Valid face) (ok : A.Loopless) {pre : Place C → Place C}
    (inv : Inverse (move C) pre) : (bands C pre).Sound A := by
  refine ⟨inv,old C S,outer C,?_,Coord.parent_ne,?_,?_,?_,?_,?_,?_⟩
  · intro r e
    exact Coord.move_ne (length_two C S ok) r.val (congrArg Subtype.val e)
  · intro x q
    change (coord C (move C x)).parent = _
    rw [moves]
    exact Coord.stay _ q
  · intro x y q
    obtain ⟨a,b,c⟩ := Coord.change (coord C x) y q
    refine ⟨?_,b,?_⟩
    · change atPos C (Coord.tail y) = _
      rw [a,left]
    change (coord C (move C x)).parent = _
    rw [moves]; exact c
  · intro y
    change (coord C (atPos C (Coord.tail y))).turn = _
    rw [right,Coord.last_turn]
  · intro f
    obtain ⟨x,t⟩ := Coord.hub (l:=C.len) f
    refine ⟨atPos C x,?_⟩
    change (coord C (atPos C x)).parent = _
    rw [right,t]
  · intro x
    change (coord C (move C x)).depth = _
    rw [moves]
    rfl
  intro y
  change (coord C (atPos C (Coord.tail y))).depth < _
  rw [right]
  exact Coord.lower y

end Boundary
end Diameter.Padding
