module

public import RangeMode.AgReadList

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)

theorem low_size (p : Format) : p.low≤p.size :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) p.mp)

theorem base_size (p : Format) : p.base≤p.size :=
  Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt p.ha) _) (low_size p)

theorem mask_size (p : Format) : (p.a+1)*p.masks≤p.size :=
  Nat.le_mul_of_pos_right _ p.lp

structure Codec {I : Type} (e : Env I) (a : I → Band.Params) (p : I → Format) : Prop
    extends Scalars e a where
  slots : Know e (fun i => (p i).a)
  span : Know e (fun i => (p i).t)
  base : Know e (fun i => (p i).base)
  low : Know e (fun i => (p i).low)
  fit : ∀ i, (p i).t≤(a i).t
  bound : ∀ i, (p i).size≤(a i).Z^10

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Format} {j l x : I → Nat}

theorem Codec.pull (h : Codec e a p) (hf : Refines e g f) :
    Codec g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toScalars.pull hf,h.slots.pull hf,h.span.pull hf,h.base.pull hf,
    h.low.pull hf,fun _ => h.fit _,fun _ => h.bound _⟩

theorem Codec.ofLog (h : Scalars e a) (hu : Know e (fun i => (p i).a))
    (hs : Know e (fun i => (p i).t)) (hl : Addr e l) (hb : ∀ i, (p i).base=2^l i)
    (ht : ∀ i, (p i).t≤(a i).t) (hc : ∀ i, (p i).size≤(a i).Z^10) :
    Codec e a p := by
  have hw : Word e (fun i => (p i).size) := h.nat (fun i => Nat.le_trans (hc i)
    (powerN _ (by decide)))
  refine ⟨h,hu,hs,?_,?_,ht,hc⟩
  · exact ((hl.exp h.room).congr (fun i => (hb i).symm)).know (hw.le (fun _ => base_size _))
  apply (((hl.mul hu.addr h.room).exp h.room).congr ?_).know (hw.le (fun _ => low_size _))
  intro i; rw [Nat.pow_mul,← hb]; rfl

theorem Scalars.codec (h : Scalars e a) (hj : Know e j)
    (hi : ∀ i, j i≤(a i).screen.rounds) : Codec e a (fun i => (a i).screen.shape (j i)) :=
  Codec.ofLog h h.w h.w (h.screenBase hj) (fun _ => filter_base ..)
    (fun i => (a i).wt) (fun i => Nat.le_trans (Sweep.Screen.descriptors (hi i))
      ((a i).power (by decide : 6≤10)))

theorem Codec.sizeWord (h : Codec e a p) : Word e (fun i => (p i).size) :=
  h.nat (fun i => Nat.le_trans (h.bound i) (powerN _ (by decide)))

theorem Codec.nLimit (h : Codec e a p) (i : I) : (p i).n≤(a i).Z^11 :=
  Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (h.fit i) (a i).tiny)
    (Nat.le_trans (base_size _) (h.bound i))) (Nat.le_of_eq Nat.pow_succ'.symm)

theorem Codec.small (h : Codec e a p) (i : I) : (p i).n≤(a i).N :=
  Nat.le_trans (h.nLimit i) (powerN _ (by decide))

theorem Codec.n (h : Codec e a p) : Know e (fun i => (p i).n) :=
  h.span.mul h.base (h.nat h.small)

theorem Codec.twice (h : Codec e a p) (i : I) : 2*(p i).t≤(a i).L :=
  Nat.le_trans (Nat.mul_le_mul_left _ (h.fit i)) (twice_t _)

theorem Codec.doubled (h : Codec e a p) : Know e (fun i => 2*(p i).t) :=
  h.room.two.mul h.span (h.logWord h.twice)

theorem Codec.masks (h : Codec e a p) : Know e (fun i => (p i).masks) :=
  h.pow h.doubled (fun i => by have := h.twice i; omega)

theorem Codec.size (h : Codec e a p) : Know e (fun i => (p i).size) :=
  (((h.slots.capSum h.room.one h.room).mul h.masks.addr h.room).mul h.low.addr h.room).know h.sizeWord

end RangeMode.AG
