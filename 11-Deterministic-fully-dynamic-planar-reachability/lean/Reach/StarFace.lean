module
public import Reach.ReducedHub

@[expose] public section

/-! If a vertex is visited twice on a face, splitting it at
the two visits disconnects the dart graph. This remains true
with retained marks and with other components present. -/
namespace Reach.Wagner
open Flux Tape
variable {X V : Type} {s : Rig X} {p : X → V} {a b x y : X}

namespace Rig

theorem change_path {l t : Rig X} (ht : l.t = t.t)
    (hr : ∀ z, l.r z = trade a b (t.r z)) (ab : t.group a b)
    (ba : t.group b a) (w : l.group x y) : t.group x y := by
  apply w.expand
  rintro u v (e|e)
  · rw [←e,hr]
    have q := t.walk_r u
    by_cases i : t.r u = a
    · rw [i,trade_left]; rw [i] at q
      exact q.trans ab
    by_cases j : t.r u = b
    · rw [j,trade_right]; rw [j] at q
      exact q.trans ba
    rw [trade_else i j]
    exact q
  rw [ht] at e
  exact .edge (.inr e)

theorem severed [Listed X] (pl : s.planar) (ne : a ≠ b) (r : Orbit s.r a b)
    (f : Orbit s.face a b) : ¬ (s.rotate a b).group a b := by
  intro w
  have t := s.walk_star r
  have eq : (s.rotate a b).group = s.group := by
    funext x y
    apply propext
    constructor
    · exact change_path rfl (fun _ => rfl) t (s.back t)
    exact change_path rfl (fun z => (trade_twice a b (s.r z)).symm) w
        ((s.rotate a b).back w)
  have c := (s.rotate a b).euler_le
  change 2*(cycles (turn s.r a b) + cycles (turn s.face a b)) ≤
    s.mass + 4 * parts (s.rotate a b).group at c
  rw [eq,split_count (f:=s.r) s.perm r ne,split_count (f:=s.face) s.face_inj f ne] at c
  unfold planar components score at pl
  omega

end Rig

theorem outer_star (l : locates s p) (u : p a = p b) (v : p x ≠ p a) (w : p x = p y) :
    Orbit (s.rotate a b).r x y := by
  have t := (l x y).mpr w
  clear w
  induction t with
  | nil => exact .nil
  | @step d z t e ih =>
    have j := (l x d).mp t
    have off := (l.next d).trans j.symm
    have na : s.r d ≠ a := fun h => v (off.symm.trans (congrArg p h))
    have nb : s.r d ≠ b := fun h => v ((off.symm.trans (congrArg p h)).trans u.symm)
    exact ih.step ((trade_else na nb).trans e)

theorem outer_group {G : Rel V} {P : PredV V}
    (l : locates s p) (u : p a = p b) (avoid : ∀ v, P v → v ≠ p a)
    (cov : covers s p (onSet G P))
    (m : P (p x)) (q : Within G P (p x) (p y)) : (s.rotate a b).group x y := by
  let z := s.rotate a b
  suffices ∀ v, Within G P (p x) v → ∀ j, p j = v → z.group x j from this _ q _ rfl
  intro v w
  induction w with
  | nil => exact fun j e => z.walk_star (outer_star l u (avoid _ m) e.symm)
  | @step i j _ f ih =>
    intro d e
    obtain ⟨k,_,r,t⟩ := cov i j f
    exact ((ih _ r).trans (z.walk_t k)).trans (z.walk_star
      (outer_star l u (t.symm ▸ avoid _ f.2.1) (t.trans e.symm)))

theorem simple_visit [Listed X] {G : Rel V} {P : PredV V}
    (pl : s.planar) (l : locates s p) (u : p a = p b) (f : Orbit s.face a b)
    (avoid : ∀ v, P v → v ≠ p a) (cov : covers s p (onSet G P))
    (m : P (p (s.t a))) (q : Within G P (p (s.t a)) (p (s.t b))) : a = b := by
  apply Classical.byContradiction
  intro n
  apply Rig.severed pl n ((l _ _).mpr u) f
  let z := s.rotate a b
  exact ((z.walk_t a).trans (outer_group l u avoid cov m q)).trans (z.back (z.walk_t b))

end Reach.Wagner
