module

public import RangeMode.AgPrices

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe

theorem groups_d (a : Band.Params) : a.bins.groups≤a.d :=
  Nat.le_trans a.bins.count_le (Bd _)

theorem charge_bound {a : Band.Params} {x y : Lists} (hx : ∀ i<a.bins.groups, a.bins.small (x i))
    (s : Nat) : a.bins.charge x y s≤a.N^2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (total_bound (fun i hi => meet_quote (hx i hi) (y i) s))
    (Nat.mul_le_mul (Nat.le_trans (groups_d _) (dN _)) (powerN _ (by decide)))

variable {I : Type} {e : Env I} {a : I → Band.Params} {s : I → Nat} {l m : I → Items}
  {S T : I → Deep.Mask} {X Y : I → Tape}

theorem ItemData.quote (h : ItemData e a l) (v : ItemData e a m)
    (hs : Know e s) (hi : ∀ i, s i<(a i).bins.seeds) :
    Eval e (fun i => (a i).bins.quote (l i) (m i) (s i)) (fun i => (a i).Z^13) := by
  apply (h.level.raiseZ (by decide : 5≤13)).letVal
  intro g hf hl
  apply ((v.level.pull hf).mono (fun _ => (a _).power (by decide))).letVal
  intro r hr hm
  have hu := hf.trans hr
  have p := h.pull hu
  have q : Seeded r a (fun i => (a i).bins.shape (l i) (m i)) s :=
    ⟨p.indexShape ((hl.pull hr).max hm),hs.pull hu,hi⟩
  apply ModVal.recover
  · exact ((ModVal.lit _ 128 _).mul (q.stats.t.modVal _)).add (q.quote p (v.pull hu))
  exact p.nat (fun i => Nat.le_trans (meet_quote (h.short i) _ _) (powerN _ (by decide)))

theorem BinInput.charge (h : BinInput e a S X) (v : BinInput e a T Y)
    (hs : Know e s) (hi : ∀ i, s i<(a i).bins.seeds) :
    Eval e (fun i => (a i).bins.charge ((a i).bins.bins (S i) (X i))
      ((a i).bins.bins (T i) (Y i)) (s i)) (fun i => edgeWork (a i) 14) := by
  refine (Access.sum (t:=fun i => (a i).Z^13) ?_ h.room h.bins.groups
    (h.square (fun _ => charge_bound (fun _ _ => bin_small ..) _))).mono
      (fun _ => scale_by _ (groups_d _) (Nat.le_refl _))
  constructor
  intro J g f j hf hj hu
  exact ((h.pull hf).items hj hu).quote ((v.pull hf).items hj hu) (hs.pull hf) (fun _ => hi _)

theorem Scalars.binSeeds (h : Scalars e a) : Know e (fun i => (a i).bins.seeds) :=
  (h.Zpow 6 (by decide)).congr (fun _ => (AG.binSeeds _).symm)

theorem BinInput.choose (h : BinInput e a S X) (v : BinInput e a T Y) :
    Eval e (fun i => (a i).bins.choose (S i) (T i) (X i) (Y i)) (fun i => edgeWork (a i) 21) := by
  have ha : Access e (fun i => (a i).bins.seeds)
      (fun i => (a i).bins.charge ((a i).bins.bins (S i) (X i)) ((a i).bins.bins (T i) (Y i)))
      (fun i => edgeWork (a i) 14) :=
    ⟨fun hf hs hi => (h.pull hf).charge (v.pull hf) hs hi⟩
  exact (ha.argmin h.room h.binSeeds (fun _ => Nat.pow_pos (Nat.pow_pos (by decide)))).mono
    (fun _ => edge_step _ (Nat.le_of_eq (binSeeds _)) (Nat.le_refl _))

end RangeMode.AG
