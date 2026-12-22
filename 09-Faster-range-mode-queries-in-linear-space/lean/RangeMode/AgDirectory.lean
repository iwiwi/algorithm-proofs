module

public import RangeMode.AgTreeDP

@[expose] public section

namespace RangeMode.AG
open Thin Bulk

def probeSpace (a : Band.Params) := max (workSquare a) (leafWords a.H)

theorem leaf_linear (a : Band.Params) :
    leafWords a.H ≤ Band.Params.bill a.c*a.B := by
  apply Nat.le_trans (leaf_fits _ Dense.charge)
  have hh : a.H.leafTime Dense.charge ≤ a.H.time Dense.charge :=
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_right _ (leaves_pos ..))
  apply Nat.le_trans hh
  apply Nat.le_trans _ a.H_cost
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Dense.gp a.core))
    (Nat.le_mul_of_pos_left _ (Dense.cp a.core))

set_option exponentiation.threshold 1024

theorem square_linear (a : Band.Params) : workSquare a ≤ a.B :=
  Nat.le_trans (Nat.mul_le_mul (order_Z a) (order_Z a))
    (Nat.le_trans (Nat.le_of_eq (Nat.pow_two a.Z).symm)
      (Nat.le_trans (a.power (by decide : 2≤1024)) a.strong))

theorem probe_linear (a : Band.Params) :
    probeSpace a ≤ Band.Params.bill a.c*a.B :=
  Nat.max_le.mpr ⟨Nat.le_trans (square_linear a)
    (Nat.le_mul_of_pos_left _ (by unfold Band.Params.bill; omega)),leaf_linear a⟩

theorem probe_small (a : Band.Params) : probeSpace a ≤ a.N^5 :=
  Nat.max_le.mpr ⟨Nat.le_trans (square_linear a)
    (Nat.le_trans (Nat.le_trans a.BQ a.QN) (Nat.le_self_pow (by decide) _)),leaf_small a⟩

theorem body_small (a : Band.Params) : a.H.body ≤ a.N^3 := by
  have hb := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) a.H_bound.1
  have ht : 3≤a.N := Nat.le_trans (by decide : 3≤2^13)
    (Nat.pow_le_pow_right (by decide) (large a))
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans hb (Nat.mul_le_mul ht (Nat.mul_le_mul a.QN a.QN))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {t s l : I → Nat}

structure Guide (e : Env I) (a : I → Band.Params) (l : I → Nat) : Prop where
  fixed : Timing (e.showing l) a
  spare : Scratch e l (fun i => probeSpace (a i))

theorem Guide.pull (h : Guide e a l) (hf : Refines e g f) :
    Guide g (fun i => a (f i)) (fun i => l (f i)) :=
  ⟨h.fixed.pull (h.spare.short hf),h.spare.pull hf⟩

theorem Guide.clock (h : Guide e a l) : Timing e a := h.fixed.pull h.spare.freeze

theorem Guide.pascal (h : Guide e a l) : Scratch e l (fun i => workSquare (a i)) :=
  h.spare.reserve (fun _ => Nat.le_max_left ..)

theorem Guide.room (h : Guide e a l) : Scratch e l (fun i => leafWords (a i).H) :=
  h.spare.reserve (fun _ => Nat.le_max_right ..)

theorem Guide.nodes (h : Guide e a l) (ht : Know e t) (hs : Know e s)
    (ht' : ∀ i, t i<order (a i)) (hs' : ∀ i, s i<order (a i)) :
    Eval e (fun i => nodesAt (a i) (t i) (s i)) (fun i => costSquare (a i)) :=
  h.fixed.tree.get h.pascal (h.clock.word (fun _ => square_word _)) ht hs ht' hs'

theorem Guide.count (h : Guide e a l) (ht : Know e t) (hs : Know e s)
    (ht' : ∀ i, t i<order (a i)) (hs' : ∀ i, s i<order (a i)) :
    Eval e (fun i => leaves (t i) (s i)) (fun i => costSquare (a i)) :=
  h.fixed.paths.get h.pascal (h.clock.word (fun _ => square_word _)) ht hs ht' hs'

theorem Guide.total (h : Guide e a l) :
    Eval e (fun i => leaves (a i).H.depth (a i).H.s) (fun i => costSquare (a i)) :=
  h.count h.clock.depth h.clock.shared (fun _ => Nat.lt_succ_self _)
    (fun _ => Nat.lt_succ_of_le (shared_small _))

theorem Guide.body (h : Guide e a l) :
    Eval e (fun i => (a i).H.body) (fun i => costSquare (a i)) := by
  have ht := h.nodes h.clock.depth h.clock.shared (fun _ => Nat.lt_succ_self _)
    (fun _ => Nat.lt_succ_of_le (shared_small _))
  apply ht.thenKnow
  have s := h.clock
  have p := s.product
  let table := fun i => nodesAt (a i) (a i).H.depth (a i).H.s
  have u := (p.A.space p.r).pull (e.next_refines table)
  have v := (p.B.space p.c).pull (e.next_refines table)
  exact (u.add (v.add (Know.bound e table).addr (s.room.pull (e.next_refines table)))
    (s.room.pull (e.next_refines table))).know
    ((s.word (x:=fun i => (a i).H.body) (fun i => Nat.lt_of_le_of_lt (body_small (a i)) (limbs (by decide)))).pull (e.next_refines table))

end RangeMode.AG
