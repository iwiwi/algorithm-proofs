module

public import RangeMode.AgItemData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet

theorem binSeeds (a : Band.Params) : a.bins.seeds=a.Z^6 := by
  rw [Atlas.seeds,a.binsZ]

theorem binT (a : Band.Params) : a.bins.t=a.t := a.eq.symm

theorem seed_N (a : Band.Params) : a.bins.seeds≤a.N := by
  rw [binSeeds]; exact powerN _ (by decide)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Meet.Shape} {u j : I → Nat}

structure LocalShape (e : Env I) (a : I → Band.Params) (p : I → Meet.Shape) : Prop
    extends Scalars e a where
  radius : ∀ i, (p i).r=(a i).r
  level : Know e (fun i => (p i).e)

theorem LocalShape.pull (h : LocalShape e a p) (hf : Refines e g f) :
    LocalShape g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.radius _,h.level.pull hf⟩

theorem Scalars.indexShape (h : Scalars e a) (hu : Know e u) :
    LocalShape e a (fun i => (a i).bins.index (u i)) :=
  ⟨h,fun _ => rfl,(h.bins.stats.index hu).level⟩

theorem LocalShape.teq (h : LocalShape e a p) (i : I) : (p i).t=(a i).t := by
  rw [Meet.Shape.t,h.radius,(a i).eq]

theorem LocalShape.zeq (h : LocalShape e a p) (i : I) : (p i).Z=(a i).Z := by
  rw [Meet.Shape.Z,h.teq]; rfl

theorem LocalShape.stats (h : LocalShape e a p) : MeetStats e p :=
  ⟨h.room,h.r.congr (fun _ => (h.radius _).symm),h.level,h.nat (fun i => by
      rw [h.zeq]; exact powerN _ (by decide))⟩

theorem LocalShape.sizeM (h : LocalShape e a p) (i : I) : (p i).m≤(a i).Z := by
  rw [←h.zeq]; have := (p i).sizeP; unfold Meet.Shape.P at this; omega

theorem LocalShape.sizeP (h : LocalShape e a p) (i : I) : (p i).P≤(a i).Z := by
  rw [←h.zeq]; exact Meet.Shape.sizeP _

theorem LocalShape.depthZ (h : LocalShape e a p) (i : I) : (p i).depth+1≤(a i).Z := by
  rw [←h.zeq]; have := (p i).tall; have := (p i).small; have := (p i).large
  unfold Meet.Shape.depth; omega

theorem LocalShape.bits (h : LocalShape e a p) : Know e (fun i => (p i).bits) :=
  h.level.add h.stats.r (h.nat (fun i => Nat.le_trans
    (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (h.sizeM i)) (ZN _)))

theorem LocalShape.m (h : LocalShape e a p) : Know e (fun i => (p i).m) :=
  h.bits.pow (h.nat (fun i => Nat.le_trans (h.sizeM i) (ZN _)))

theorem LocalShape.bL (h : LocalShape e a p) (i : I) : 2*(p i).b≤(a i).L := by
  rw [Meet.Shape.b,h.teq]; have := (a i).ample; unfold Band.Params.L; omega

theorem LocalShape.hashBits (h : LocalShape e a p) : Know e (fun i => (p i).b) :=
  (h.lit 3 (by decide)).mul h.stats.t (h.logWord (fun i => Nat.le_trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)) (h.bL i)))

theorem LocalShape.hashWidth (h : LocalShape e a p) (hj : Know e j)
    (hi : ∀ i, j i≤(p i).r) :
    Know e (fun i => (p i).bits+2*j i) := by
  have hb i := Nat.le_trans ((p i).reg (hi i)) (show (p i).b≤(a i).L from
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) (h.bL i))
  exact h.bits.add (h.room.two.mul hj (h.logWord (fun i => Nat.le_trans
    (Nat.le_add_left ..) (hb i)))) (h.logWord hb)

end RangeMode.AG
