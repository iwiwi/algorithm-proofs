module
public import Reach.CutInterval

@[expose] public section

/-! Finite combinatorial maps. Paired darts form edges. A fixed point
of the pairing is a marked corner, left in place by edge deletion. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y : Type}

structure Rig (X : Type) where
  r : X → X
  t : X → X
  perm : Inject r
  inv : ∀ x, t (t x) = x

namespace Rig
variable (s : Rig X) {x y a b : X}

theorem mate : Inject s.t := by
  intro x y e; rw [← s.inv x,← s.inv y,e]

def face := s.r ∘ s.t

theorem face_inj : Inject s.face := comp_inj s.perm s.mate

def nav : Rel X := fun x y => s.r x = y ∨ s.t x = y
abbrev group := Path s.nav
def solid := ∀ x y, s.group x y

noncomputable def components := parts s.group
noncomputable def mass := size (fun x => s.t x ≠ x)
noncomputable def score := 2 * (cycles s.r + cycles s.face)
def flat := s.mass + 4 ≤ s.score

theorem walk_r (x) : s.group x (s.r x) := .edge (.inl rfl)
theorem walk_t (x) : s.group x (s.t x) := .edge (.inr rfl)
theorem walk_face (x) : s.group x (s.face x) := (s.walk_t x).step (.inl rfl)

theorem walk_star (p : Orbit s.r x y) : s.group x y :=
  p.expand (fun _ _ h => .edge (.inl h))

theorem walk_rim (p : Orbit s.face x y) : s.group x y :=
  p.expand (fun u _ h => (s.walk_t u).step (.inl h))

variable [Listed X]

theorem back (p : s.group x y) : s.group y x := by
  induction p with
  | nil => exact .nil
  | @step u v _ e ih =>
    rcases e with rfl|rfl
    · exact (s.walk_star (orb_rev s.perm (orbit_edge _ u))).trans ih
    exact (Path.edge (E:=s.nav) (.inr (s.inv u))).trans ih

theorem same : s.group x = s.group y ↔ s.group x y := by
  refine ⟨fun h => (congrFun h y).symm ▸ (show s.group y y from .nil),fun h => ?_⟩
  funext z; apply propext
  exact ⟨fun p => (s.back h).trans p,fun p => h.trans p⟩

theorem components_one (h : s.solid) (u : X) : s.components = 1 := by
  exact parts_by_list (l:=[u]) (f:=s.group) (by simp) (fun v =>
    ⟨u,.head _,s.same.mpr (h _ _)⟩)

omit [Listed X] in
theorem no_edges (h : ∀ x, s.t x = x) :
    s.score = 4*s.components := by
  have k : s.face = s.r := funext (fun x => congrArg s.r (h x))
  have e : s.group = Orbit s.r := by
    funext x y; apply propext; refine ⟨fun p => ?_,s.walk_star⟩
    exact p.expand (fun u v t => t.elim (fun a => .edge a) (fun b =>
      show Orbit s.r u v from by rw [← b,h]; exact .nil))
  rw [score,k,components,e,cycles]
  omega

omit [Listed X] in
noncomputable def rotate (a b : X) : Rig X :=
  ⟨turn s.r a b,s.t,turn_inj s.perm a b,s.inv⟩

omit [Listed X] in
theorem rotate_face (a b : X) : (s.rotate a b).face = turn s.face a b := rfl

omit [Listed X] in
theorem fixes_trade (u : s.t a = a) (v : s.t b = b) (x : X) :
    s.t (trade a b x) = trade a b (s.t x) := by
  by_cases h : x = a
  · rw [h,u,trade_left,v]
  by_cases k : x = b
  · rw [k,v,trade_right,u]
  have pa : s.t x ≠ a := fun e => h (s.mate (e.trans u.symm))
  have pb : s.t x ≠ b := fun e => k (s.mate (e.trans v.symm))
  rw [trade_else h k,trade_else pa pb]

omit [Listed X] in
noncomputable def pair (u : s.t a = a) (v : s.t b = b) : Rig X :=
  ⟨s.r,turn s.t a b,s.perm,fun x => by
    rw [turn,turn,s.fixes_trade u v,s.inv,trade_twice]⟩

omit [Listed X] in
theorem pair_a (u : s.t a = a) (v : s.t b = b) : (s.pair u v).t a = b := by
  change trade a b (s.t a) = b
  rw [u,trade_left]

omit [Listed X] in
theorem pair_b (u : s.t a = a) (v : s.t b = b) : (s.pair u v).t b = a := by
  change trade a b (s.t b) = a
  rw [v,trade_right]

omit [Listed X] in
theorem pair_else (u : s.t a = a) (v : s.t b = b) (h : x ≠ a) (k : x ≠ b) :
    (s.pair u v).t x = s.t x := by
  change trade a b (s.t x) = s.t x
  exact trade_else (fun e => h (s.mate (e.trans u.symm))) (fun e => k (s.mate (e.trans v.symm)))

theorem pair_mass (u : s.t a = a) (v : s.t b = b) (n : a ≠ b) :
    (s.pair u v).mass = s.mass+2 := by
  have eq (x : X) : (s.pair u v).t x ≠ x ↔ x = a ∨ x = b ∨ s.t x ≠ x := by
    by_cases h : x = a
    · rw [h,s.pair_a u v]; simp [n.symm]
    by_cases k : x = b
    · rw [k,s.pair_b u v]; simp [n]
    simp [h,k,s.pair_else u v h k]
  rw [mass,mass,size_ext eq,size_add (a:=a) (by simp [n,u]),
    size_add (a:=b) (by simp [v]),Nat.add_assoc]

omit [Listed X] in
theorem pair_face (u : s.t a = a) (v : s.t b = b) :
    (s.pair u v).face = turn s.face (s.r a) (s.r b) := by
  funext x
  by_cases h : x = a
  · rw [h,show (s.pair u v).face a = s.r ((s.pair u v).t a) from rfl,
      s.pair_a u v,turn,face,Function.comp_apply,u,trade_left]
  by_cases k : x = b
  · rw [k,show (s.pair u v).face b = s.r ((s.pair u v).t b) from rfl,
      s.pair_b u v,turn,face,Function.comp_apply,v,trade_right]
  have sa : s.face x ≠ s.r a := fun e => h (s.mate ((s.perm e).trans u.symm))
  have sb : s.face x ≠ s.r b := fun e => k (s.mate ((s.perm e).trans v.symm))
  rw [show (s.pair u v).face x = s.r ((s.pair u v).t x) from rfl,
    s.pair_else u v h k,turn,trade_else sa sb]
  rfl

theorem pair_grow (u : s.t a = a) (v : s.t b = b) (n : a ≠ b)
    (on : Orbit s.face a b) : (s.pair u v).score = s.score + 2 := by
  have h : Orbit s.face (s.r a) (s.r b) := by
    have step (x) (k : s.t x = x) : Orbit s.face x (s.r x) := .edge (congrArg s.r k)
    exact ((orb_rev s.face_inj (step a u)).trans on).trans (step b v)
  have c : cycles (s.pair u v).face = cycles s.face + 1 := by
    rw [s.pair_face u v]; exact split_count s.face_inj h (fun e => n (s.perm e))
  rw [score,c,score,show (s.pair u v).r = s.r from rfl]; omega

theorem pair_flat (u : s.t a = a) (v : s.t b = b) (n : a ≠ b)
    (on : Orbit s.face a b) (e : s.flat) : (s.pair u v).flat := by
  unfold flat at e ⊢
  rw [s.pair_mass u v n,s.pair_grow u v n on]
  omega

end Rig
end Reach.Wagner
