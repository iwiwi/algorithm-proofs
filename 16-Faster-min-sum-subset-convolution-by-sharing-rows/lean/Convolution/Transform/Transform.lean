module

public import Convolution.Transform.HeightCost

@[expose] public section
set_option autoImplicit false

/-! Interface to a transform with arbitrary input bounds. The stride
is an explicit integer in the machine data. -/

namespace MSSC.Shifts
variable {A I : Type} [Model A] {n d m s : I → Nat} {x : I → A} {f : I → Grid}

theorem short_transform (hp : Poly n d) (m s : I → Nat) (sf : ShortTable n f) :
    ShortTable n (fun i => applyRows (2^d i) (m i) (s i) (f i)) := by
  obtain ⟨u,hu,fu⟩ := sf.cap
  apply ShortTable.ofBound ((Small.pow2 hp).mul (Small.pow2 hu))
  exact fun i => array_bound fun k _ z _ =>
    transform_bound (fun j _ t => fu i (j,t)) k z

def transform_work (hd : Fast n x d) (hp : Poly n d) (hm : Known n x m)
    (hs : Known n x s) (hf : Fast n x f) (sf : ShortTable n f)
    (pos : ∀ i, 0 < m i) (eq : ∀ i, 2^d i*s i=m i) :
    Work n x (fun i => applyRows (2^d i) (m i) (s i) (f i)) (fun i => 2^d i*m i) := by
  apply (hd.pair (hm.fast.pair (hs.fast.pair hf))).before
  refine ⟨Height.cost.program,?_⟩
  obtain ⟨u,hu,fu⟩ := sf.cap
  let c i := d i + bits (m i) + u i
  let a i : Height := ⟨c i,d i,m i,s i,f i,(by unfold c; omega),
    Nat.le_trans (bits_pow_bound _) (Nat.pow_le_pow_right (by decide) (by unfold c; omega)),
    pos i,eq i,fun p => Nat.le_trans (fu i p)
      (Nat.pow_le_pow_right (by decide) (by unfold c; omega))⟩
  exact ((Height.cost.pull a).rebase ((hp.add hm.small.bits_nat).add hu)).realized

theorem applyRows_at {h m k z : Nat} {s : Nat} {f : Grid}
    (hk : k < h) (hz : z < m) :
    applyRows h m s f (k,z) = transform h m s (fun i t => f (i,t)) k z :=
  lookup _ hk hz

end MSSC.Shifts
