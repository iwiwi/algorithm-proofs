module
public import Reach.PasteMaps

@[expose] public section

/-! Drawing across a cut vertex or a separating pair. At a pair the
extra edge on each side ensures that the two second corners are on
the same merged face. Excess and duplicate edges are then erased. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G H J : Rel V} {a b : V}

structure Split (G H J : Rel V) : Prop where
  sym : both G
  irr : clean G
  conn : linked G
  left : ∀ x, endAt H x → endAt G x
  right : ∀ x, endAt J x → endAt G x
  cover : ∀ x y, G x y → H x y ∨ J x y

namespace Split
variable (s : Split G H J) (l : Drawing H) (r : Drawing J)

theorem finish (s : Split G H J) (l : Drawing H) (r : Drawing J)
    (f : Rig (l.X ⊕ r.X)) (t : f.t = Sum.map l.s.t r.s.t)
    (loc : locates f (Sum.elim l.p r.p)) (plan : f.flat) :
    Nonempty (Drawing G) := by
  obtain ⟨x⟩ := l.dart
  apply simplify s.sym s.irr s.conn ⟨.inl x⟩ f (Sum.elim l.p r.p) loc _ _ plan
  · rintro (u|v)
    · exact s.left _ (l.present _)
    · exact s.right _ (r.present _)
  intro x y e
  have q : ink (l.s.union r.s) (Sum.elim l.p r.p) x y :=
    ink_union.mpr ((s.cover _ _ e).imp (l.joins _ _).mp (r.joins _ _).mp)
  unfold ink
  rw [t]
  exact q

theorem one (s : Split G H J) (l : Drawing H) (r : Drawing J) (u : endAt H a)
    (v : endAt J a) (common : ∀ w, endAt H w → endAt J w → w = a) :
    Nonempty (Drawing G) := by
  obtain ⟨i,m⟩ := (l.at_iff _).mp u
  obtain ⟨j,n⟩ := (r.at_iff _).mp v
  apply s.finish l r (l.s.paste r.s i j) rfl _ (l.s.flat_paste r.s l.flat r.flat _ _)
  have all (x y) (h : l.p x = r.p y) : l.p x = a :=
    common _ (l.present _) (h.symm ▸ r.present y)
  intro x y
  rw [star_paste l.spot r.spot m n]
  cases x <;> cases y <;> simp <;> grind

theorem side (l : Drawing H) (e : H a b) :
    ∃ x y, l.p x = a ∧ l.p y = b ∧ Orbit l.s.face x y := by
  obtain ⟨x,_,h,t⟩ := (l.joins _ _).mp e
  exact ⟨x,l.s.face x,h,(l.spot.next _).trans t,orbit_edge _ _⟩

theorem two (s : Split G H J) (l : Drawing H) (r : Drawing J) (ne : a ≠ b)
    (u : H a b) (v : J a b) (common : ∀ w, endAt H w → endAt J w → w = a ∨ w = b) :
    Nonempty (Drawing G) := by
  obtain ⟨i,t,p,g,f⟩ := side l u
  obtain ⟨j,w,q,h,k⟩ := side r v
  have all (x y) (e : l.p x = r.p y) : l.p x = a ∨ l.p x = b :=
    common _ (l.present _) (e.symm ▸ r.present y)
  obtain ⟨diff,star⟩ := star_twice l.spot r.spot p q g h ne all
  have start := l.s.flat_paste r.s l.flat r.flat i j
  have endFace := l.s.paste_face r.s i j f k
  exact s.finish l r _ rfl star ((l.s.paste r.s i j).flat_rotate start diff endFace)

end Split

def seed : Rig Bool := ⟨id,(!·),fun {_ _} h => h,by simp⟩

theorem seed_flat : seed.flat := by
  have t : cycles seed.r = 2 := (id_count Bool).trans pop_bool
  have m : seed.mass = 2 := by
    rw [Rig.mass,size_ext (B:=fun _ => True) (by intro x; cases x <;> decide),size_all,pop_bool]
  have f : cycles seed.face = 1 := by
    apply parts_by_list (f:=Orbit seed.face) (l:=[false]) (by simp)
    intro x
    refine ⟨false,.head _,(orb_eq seed.face_inj).mpr ?_⟩
    cases x with
    | false => exact .nil
    | true => exact .edge rfl
  rw [Rig.flat,Rig.score,m,t,f]; decide

theorem two_nodes (sym : both G) (k : clean G) (con : linked G)
    (m : G a b) (pair : ∀ x, endAt G x → x = a ∨ x = b) :
    Nonempty (Drawing G) := by
  let p : Bool → V := fun z => if z then b else a
  have n : a ≠ b := fun e => k _ (e ▸ m : G b b)
  have inj : Inject p := by rintro (_|_) (_|_) <;> simp [p,n,n.symm]
  have star : locates seed p := by
    intro x y
    constructor
    · exact orbit_const (fun _ => rfl)
    intro h; rw [inj h]; exact .nil
  apply simplify sym k con ⟨false⟩ seed p star _ _ seed_flat
  · intro x; cases x
    · exact ⟨b,m⟩
    exact sym.at_right m
  intro x y h
  rcases pair x ⟨y,h⟩ with rfl|rfl <;> rcases pair y (sym.at_right h) with rfl|rfl
  · exact (k _ h).elim
  · exact ⟨false,by decide,rfl,rfl⟩
  · exact ⟨true,by decide,rfl,rfl⟩
  exact (k _ h).elim

end Reach.Wagner
