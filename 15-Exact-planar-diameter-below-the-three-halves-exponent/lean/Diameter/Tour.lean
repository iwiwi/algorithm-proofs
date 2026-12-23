module

public import Diameter.Breadth
public import Diameter.BucketPrefix

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit Cycles PathOrder

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {b : (A.mirror face).Tree} {a : A.Tree} {s d : D} {x : V} {z : View V D}

theorem window (S : A.Sphere face n h f) (start : A.vertex s = a.root)
    (ne : x ≠ a.root) (d : D) :
    (rank a s (A.rev (a.pick x)) < rank a s d ∧ rank a s d ≤ rank a s (a.pick x)) ↔
    a.Under x (A.vertex d) := by
  refine ⟨?_,inside_bounds S start ne⟩
  rintro ⟨lo,hi⟩
  have tip : a.Under x (A.vertex (a.pick x)) := by rw [a.origin]; exact .self
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · rwa [rank_inj S eq]
  exact Classical.byContradiction fun no =>
    Nat.not_le_of_gt lo (enter_before S ne lt no tip).1

theorem oriented (S : A.Sphere face n h f) (start : A.vertex s = a.root) (d : D) :
    a.Up d ↔ a.on d ∧ rank a s (A.rev d) < rank a s d := by
  have less (x : D) (q : a.Up x) : rank a s (A.rev x) < rank a s x := by
    have e := (inside_bounds S start q.1
      (d:=x) (show a.Under (A.vertex x) (A.vertex x) from .self)).1
    rwa [q.2] at e
  refine ⟨fun u => ⟨.inl u,less _ u⟩,?_⟩
  rintro ⟨u|u,lt⟩
  · exact u
  have t := less _ u
  rw [a.dual] at t
  omega

def walk (A : Layout V D) (z : View V D) (d : D) :=
  if z.chosen d then A.next d else A.rot d

theorem walk_eq (ok : A.Valid face) (p : Layout.Pair a b) (q : Breadth a z) :
    walk A z = contour b := by
  rw [←PathOrder.dual ok p]
  funext d
  by_cases u : a.on d
  · simp [walk,q.mask,u,on_tree u]
  simp [walk,q.mask,u,skip u]

variable [DecidableEq D]

def tour (J : Index D h) (step : D → D) (s : D) : Meter (D → Nat) :=
  let t := scan (code J) step s h s 0 .empty
  let r := Slots.store J (fun d => t.out.key (code J d))
  ⟨Slots.atKey J r.out,t.work+r.work+2⟩

def tourFee (h k : Nat) := h*(k+4)+(2+(k+1+4)*h)+2

theorem tour_spec (S : A.Sphere face n h f) (a : A.Tree) (s : D)
    {step : D → D} (eq : step = contour a) (cap : h ≤ 2^k) :
    let z := tour S.darts step s
    z.out = rank a s ∧ z.work ≤ tourFee h k := by
  subst step
  have o : Orbits (contour a) (fun _ => ()) :=
    ⟨by rintro ⟨⟩; exact ⟨s,rfl⟩,fun x y => ⟨fun _ => full S _ _ _,fun _ => rfl⟩⟩
  have key := codes S.darts cap
  obtain ⟨v,c⟩ := scan_spec S.darts o key (g:=s) rfl (offset_start _ s) (S.darts.bound _) .empty
  let t := scan (code S.darts) (contour a) s h s 0 .empty
  have m := Slots.cost S.darts (g:=fun d => t.out.key (code S.darts d))
    (k:=k+1) (fun d => Trie.key_cost _ (key.size d))
  constructor
  · funext d
    dsimp only [tour]
    rw [Slots.load]
    exact (v d).trans (ite_eq_left ⟨rfl,Nat.zero_le _⟩)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans c
    (Nat.mul_le_mul_right _ (S.darts.bound _))) m) _

variable [Inhabited D]

def sample (J : Index D h) (H : Index F f) (face : D → F) : Meter (F → D) :=
  let t := first (code H) face J.list
  let r := Slots.store H (fun x => t.out.key (code H x))
  ⟨Slots.atKey H r.out,h+1+t.work+r.work⟩

def sampleFee (h f k : Nat) := h+1+(1+h*(k+2))+(2+(k+1+4)*f)

omit [DecidableEq D] in
theorem sample_spec (S : A.Sphere face n h f) (cap : f ≤ 2^k) :
    let z := sample S.darts S.faces face
    (∀ x, face (z.out x) = x) ∧ z.work ≤ sampleFee h f k := by
  have key := codes S.faces cap
  let t := first (code S.faces) face S.darts.list
  have c := first_cost key face S.darts.list
  rw [S.darts.length] at c
  have base := Slots.cost S.faces (g:=fun x => t.out.key (code S.faces x))
    (k:=k+1) (fun x => Trie.key_cost _ (key.size x))
  refine ⟨fun x => ?_,Nat.add_le_add (Nat.add_le_add_left c _) base⟩
  dsimp only [sample]
  rw [Slots.load]
  exact first_all key S.regions S.darts _

end Diameter.Separator
