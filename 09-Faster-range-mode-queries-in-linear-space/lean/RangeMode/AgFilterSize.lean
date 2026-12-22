module

public import RangeMode.AgKit

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {a : I → Band.Params}
  {j x y u v : I → Nat} {A : I → List Nat}

theorem Scalars.bins (h : Scalars e a) : BundleStats e (fun i => (a i).bins) := by
  refine ⟨⟨h.room,h.r,h.word ?_⟩,h.pow (h.b.sub h.r) ?_⟩
  · intro i; rw [binsZ]; exact small_z (by decide)
  intro i; unfold Band.Params.L; omega

theorem Scalars.largeLit (h : Scalars e a) (k : Nat) (hk : k≤8191) (hx : Know e x)
    (hu : ∀ i, x i≤(a i).N) : Know e (fun i => k*x i) :=
  (h.lit k hk).mul hx (h.word (fun i => Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (by omega : k≤8192) (hu i)) (headroom _)))

theorem Scalars.BN (h : Scalars e a) : Word e (fun i => 2*(a i).B) :=
  h.word fun i => by
    have := (a i).BQ; have := (a i).QN; have := headroom (a i); omega

theorem Scalars.screenN (h : Scalars e a) (hj : Know e j) :
    Know e (fun i => (a i).screen.n (j i)) ∧ Word e (fun i => (a i).screen.n (j i)) :=
  ⟨hj.eqIf (Know.zero e) (h.room.two.mul h.B h.BN) h.B,
    h.BN.le (fun i => by change (if j i=0 then 2*(a i).B else (a i).B)≤_; split <;> omega)⟩

theorem Scalars.screenLists (h : Scalars e a) :
    Know e (fun i => (a i).screen.listSize) :=
  h.largeLit 32 (by decide) h.B (fun i => Nat.le_trans (a i).BQ (a i).QN)

theorem Scalars.screenRad (h : Scalars e a) : Addr e (fun i => (a i).screen.rad) :=
  (h.room.two.capProduct h.t h.room).exp h.room

theorem Scalars.screenSeeds (h : Scalars e a) : Addr e (fun i => (a i).screen.seeds) :=
  (h.room.two.addr.mul (h.room.two.capProduct h.t h.room) h.room).exp h.room

theorem Scalars.contexts (h : Scalars e a) :
    Addr e (fun i => (a i).screen.contexts) :=
  (h.G.addr.mul (h.Z.addr.powNat h.room 8) h.room).congr (fun i => (a i).contexts.symm)

theorem Scalars.code (h : Scalars e a) (hx : Know e x) (hy : Know e y)
    (hu : Know e u) (hv : Know e v) :
    Addr e (fun i => (a i).screen.code (x i) (y i) (u i) (v i)) :=
  ((hx.addr.pair hy.addr h.screenRad h.room).pair hu.addr h.screenRad h.room).pair
    hv.addr h.screenSeeds h.room

theorem filter_base (a : Band.Params) (j : Nat) :
    (a.screen.shape j).base = 2^(a.r-1+j+2*a.r) := by
  change 2^(a.r-1+j)*(a.w*a.tail)=_
  rw [a.shape,a.eq,Nat.pow_add 2 (a.r-1+j) (2*a.r),show 2*a.r=a.r+a.r from Nat.two_mul _,Nat.pow_add 2 a.r a.r]

theorem Scalars.screenBase (h : Scalars e a) (hj : Know e j) :
    Addr e (fun i => (a i).r-1+j i+2*(a i).r) :=
  ((h.r.sub h.room.one).capSum hj h.room).add (h.room.two.capProduct h.r h.room) h.room

theorem Scalars.screenLow (h : Scalars e a) (hj : Know e j) :
    Addr e (fun i => ((a i).screen.shape (j i)).low) := by
  apply (((h.screenBase hj).mul h.w.addr h.room).exp h.room).congr
  intro i
  rw [Nat.pow_mul,←filter_base]; rfl

theorem Scalars.screenSize (h : Scalars e a) (hj : Know e j) :
    Addr e (fun i => ((a i).screen.shape (j i)).size) :=
  format_size (p:=fun i => (a i).screen.shape (j i)) h.room h.w h.w (h.screenLow hj)

theorem Scalars.screenReplies (h : Scalars e a) (j : I → Nat) :
    Addr e (fun i => ((a i).screen.stage (j i)).replies) :=
  ((((h.lit 4 (by decide)).capProduct h.r h.room).add h.room.one.addr h.room).mul
    h.w.addr h.room).exp h.room |>.congr (fun _ => Nat.pow_mul ..)

theorem Indexing.scoring (h : Indexing e a A) (hx : Know e x) (hy : Know e y) :
    Instant e (fun i => RangeMode.score ((a i).common.P (A i)) (x i) (y i)) :=
  ⟨fun hf hk => (h.pull hf).score (hx.pull hf) (hy.pull hf) hk⟩

end RangeMode.AG
