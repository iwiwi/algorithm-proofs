module
public import Reach.WheelProof

@[expose] public section

/-! Uniform local expansion with a constant bound on the number of output records per input occurrence. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {D : I → Needles} {a : I → Needle} {i k b m r : I → Nat} {T : I → Tree Nat}

theorem fast_keep (p : Quick Γ i) (q : Quick Γ k) (s : Quick Γ b) :
    Quick Γ (fun j => keep (i j) (k j) (b j)) :=
  ((p.eqNat q).neg.both ((q.eqNat s).neg.orElse (p.lt q))).congr (by intro j; apply Bool.eq_iff_iff.mpr; simp [keep])

theorem fast_after (p : Quick Γ i) (q : Quick Γ k) (s : Quick Γ b) :
    Quick Γ (fun j => after (i j) (k j) (b j)) :=
  (((p.eqNat s).neg.both ((q.eqNat s).neg.orElse (s.lt p))).ifTrue
    ((constant _ 2).code s) ((constant _ 0).code p)).congr
      (by intro j; simp [after,before,backward,spoke])

theorem fast_rod (p : Quick Γ i) (q : Quick Γ k) :
    Quick Γ (fun j => rod (i j) (k j)) :=
  (constant _ 0).code (p.min q)

theorem fast_radial (p : Quick Γ i) (u : Quick Γ m) (q : Quick Γ k) (s : Quick Γ b) :
    Quick Γ (fun j => radial (i j) (m j) (k j) (b j)) :=
  ((constant _ 0).code p).pair (((constant _ 0).code u).pair
    (((fast_keep p q s).ifTrue ((constant _ 1).code p) (fast_after p q s)).pair
      (p.pair (u.pair (fast_rod p u)))))

theorem fast_along (p : Quick Γ i) (q : Quick Γ k) (s : Quick Γ b) :
    Quick Γ (fun j => along (i j) (k j) (b j)) :=
  let u := (constant _ 1).code p
  u.pair (((constant _ 2).code p).pair ((fast_after p q s).pair (p.pair (q.pair u))))

theorem fast_back (p : Quick Γ i) (q : Quick Γ k) :
    Quick Γ (fun j => back (i j) (k j)) :=
  let u := (constant _ 1).code p
  ((constant _ 2).code p).pair (u.pair (((constant _ 0).code q).pair (q.pair (p.pair u))))

theorem few_emit (t : Quick Γ T) (h : Quick Γ a) :
    Few Γ (fun i => emit (T i) (a i)) := by
  have p := h.first
  have q := h.second.second
  have s := t.lookup p (constant _ 0)
  exact ⟨(fast_radial p h.second.first q s).cons
    ((fast_keep p q s).ifTrue ((fast_along p q s).cons ((fast_back p q).cons (empty _))) (empty _)),
    Soft.weaken (tinyConst _ 3) (fun _ => emit_bound ..)⟩

end Reach.Wheel
