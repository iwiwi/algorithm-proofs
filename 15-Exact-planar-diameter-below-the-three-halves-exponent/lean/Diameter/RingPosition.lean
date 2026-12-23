module

public import Diameter.DyadicRing

@[expose] public section

/-!
# Geometry of ring positions

Depth zero uses the occurrences of an input face. Higher depths
refer to distinct added vertices. The hub belongs to no ring.
-/

namespace Diameter.Padding

open CycleRanks Planar.QCircuit

structure Coord {F : Type} (l : F → Nat) where
  face : F
  depth : Nat
  i : Nat
  bound : depth ≤ l face / 2
  fits : i < width (l face) depth

abbrev Ring {F : Type} (l : F → Nat) := {x : Coord l // 0 < x.depth}

namespace Coord

variable {D F : Type} {l : F → Nat} {u v : Coord l} {y : Ring l}

theorem eq (p : u.face = v.face) (q : u.depth = v.depth) (z : u.i = v.i) : u = v := by
  cases u;cases v;congr

def move (x : Coord l) : Coord l :=
  ⟨x.face,x.depth,roll _ x.i,x.bound,rolled x.fits⟩

def moveR (r : Ring l) : Ring l := ⟨r.val.move,r.property⟩

theorem move_ne (p : ∀ z, 2 ≤ l z) (x : Coord l) : x.move ≠ x :=
  fun e => turn_ne (width_two (p _) x.bound) x.fits (congrArg Coord.i e)

theorem move_one (u v : Coord l) (e : u.move = v.move) : u = v := by
  have a := congrArg Coord.face e
  have b := congrArg Coord.depth e
  change u.face = v.face at a
  change u.depth = v.depth at b
  apply eq a b
  have t : roll (width (l u.face) u.depth) u.i = roll (width (l v.face) v.depth) v.i :=
    congrArg Coord.i e
  have h := u.fits
  have g := v.fits
  rw [a,b] at t h
  unfold roll at t
  split at t <;> split at t <;> omega

def below (x : Coord l) := x.depth < l x.face / 2

instance (x : Coord l) : Decidable x.below := inferInstanceAs (Decidable (_ < _))

def up (x : Coord l) (e : x.below) : Ring l :=
  ⟨⟨x.face,x.depth+1,upper x.depth x.i,e,up_lt x.fits⟩,Nat.succ_pos _⟩

def parent (x : Coord l) : Ring l ⊕ F :=
  if e : x.below then .inl (x.up e) else .inr x.face

def tail (r : Ring l) : Coord l :=
  let x := r.val
  ⟨x.face,x.depth-1,last (l x.face) (x.depth-1) x.i,
    Nat.le_trans (Nat.sub_le ..) x.bound,last_lt ..⟩

def terminal (x : Coord l) := x.i = last (l x.face) x.depth (upper x.depth x.i)

instance (x : Coord l) : Decidable x.terminal := inferInstanceAs (Decidable (_ = _))

def turn (x : Coord l) : Option (Ring l) :=
  if e : x.below then if x.terminal then some (x.up e) else none else none

theorem parent_ne (r : Ring l) : r.val.parent ≠ .inl r := by
  unfold parent
  split
  next h =>
    intro q
    exact Nat.succ_ne_self r.val.depth (congrArg (fun z => z.val.depth) (Sum.inl.inj q))
  simp

theorem stay (x : Coord l) (h : x.turn = none) : x.move.parent = x.parent := by
  by_cases e : x.below
  · have q : x.move.below := e
    have no : ¬ x.terminal := by
      intro b
      simp [turn,e,b] at h
    rw [parent,dite_eq_left q,parent,dite_eq_left e]
    exact congrArg Sum.inl (Subtype.ext (eq rfl rfl (same x.fits no)))
  have q : ¬ x.move.below := e
  rw [parent,dite_eq_right q,parent,dite_eq_right e]
  rfl

theorem change (x : Coord l) (r : Ring l) (h : x.turn = some r) :
    tail r = x ∧ x.parent = .inl r ∧ x.move.parent = .inl (moveR r) := by
  unfold turn at h
  split at h
  next e =>
    split at h
    next b =>
      obtain rfl := Option.some.inj h
      have q : x.move.below := e
      rw [parent,dite_eq_left e,parent,dite_eq_left q]
      exact ⟨eq rfl rfl (Eq.symm b),rfl,
        congrArg Sum.inl (Subtype.ext (eq rfl rfl (after x.fits b)))⟩
    contradiction
  contradiction

theorem lower (r : Ring l) : (tail r).depth < r.val.depth :=
  Nat.sub_lt r.property (by decide)

theorem last_turn (r : Ring l) : (tail r).turn = some r := by
  have e : (tail r).below := Nat.lt_of_lt_of_le (lower r) r.val.bound
  have a : r.val.depth-1+1 = r.val.depth := Nat.sub_add_cancel r.property
  have m : upper (r.val.depth-1) (last (l r.val.face) (r.val.depth-1) r.val.i) = r.val.i :=
    upper_last (by rw [a]; exact r.val.fits)
  have b : (tail r).terminal := by
    simp only [terminal,tail,m]
  rw [turn,dite_eq_left e,ite_eq_left b]
  exact congrArg some (Subtype.ext (eq rfl a m))

theorem hub (x : F) : ∃ t : Coord l, t.parent = .inr x := by
  let c : Coord l := ⟨x,l x/2,0,Nat.le_refl _,width_pos ..⟩
  have e : ¬ c.below := Nat.lt_irrefl _
  exact ⟨c,dite_eq_right e⟩

end Coord
end Diameter.Padding
