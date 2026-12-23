module

public import Convolution.Flow.Batches
public import Convolution.Equality.Prepare

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Input lookup tables, deterministic code construction and prime pools
fit the separate storage allowances. The same small records are used. -/

namespace MSSC
variable {A B I J : Type} [Model A] [Model B] {n k lo : I → Nat} {d : I → SplitPlan} {x : I → A} {q : I → Chart}
    {f : I → Table} {u : I → Int}

def Loaded.keyedRoom {W : I → Weights} (h : Loaded n x f) (hd : Configured n x d)
    (hl : Known n x lo) (hw : Known n x W) (pos : ∀ i, 0 < lo i) :
    Certified (Work n x (fun i => MSSC.keyed (d i).n (lo i) (W i) (f i)) (fun i => SplitPlan.room (d i)))
      (ShortTable n (fun i => MSSC.keyed (d i).n (lo i) (W i) (f i))) := by
  let l i := cube (d i).n
  have hs := ShortRows.cube hd.N.poly
  have v := (h.member l).read (hs.arg x)
  have e := (v.iadd ((hw.member l).phase (hs.arg x))).imod (hl.member l).cast
    (by intro z; simpa using pos z.1)
  exact ⟨hd.roomCube.support hs hd.roomSize (fun _ => nodup_cube _) e,.on e.small⟩

def Loaded.powerRoom (h : Loaded n x f) (hd : Configured n x d) (r : Nat) :
    Certified (Work n x (fun i => MSSC.powerTable (d i).n r (f i)) (fun i => SplitPlan.room (d i)))
      (ShortTable n (fun i => MSSC.powerTable (d i).n r (f i))) := by
  have hs := ShortRows.cube hd.N.poly
  have v := ((h.member _).read (hs.arg x)).powInt r
  exact ⟨hd.roomCube.support hs hd.roomSize (fun _ => nodup_cube _) v,.on v.small⟩


variable {a : I → Frame}

def Layout.roomCode (h : Layout n x a) :
    Work n x (fun z => (a z).code) (fun z => (a z).q.plan.room) := by
  apply (matrix_work h.m h.t).weaken
  intro z
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    (Nat.pow_le_pow_right (by decide) (Frame.addressFit (h.ok z)))) (a z).q.plan.bitsRoom

theorem room_within (h : Poly n (fun z => (q z).bound)) (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * SplitPlan.room (q z).plan)
      (fun z => SplitPlan.midRoom (q z).plan) := by
  apply ((Within.refl _ _).factor h.extra).mono
  intro z
  rw [Chart.limit_eq,SplitPlan.midRoom,(q z).cap_eq (hk z)]
  exact Nat.le_of_eq (by ac_rfl)

theorem room_search (h : Poly n (fun z => (q z).bound))
    (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * SplitPlan.midRoom (q z).plan)
      (fun z => SplitPlan.endRoom (q z).plan) := by
  apply ((Within.refl _ _).factor h.extra).mono
  intro z
  rw [Chart.limit_eq,SplitPlan.endRoom,(q z).cap_eq (hk z)]
  exact Nat.le_of_eq (by ac_rfl)

theorem room_primes (h : Poly n (fun z => (q z).bound))
    (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * (q z).limit (k z))
      (fun z => SplitPlan.endRoom (q z).plan) := by
  apply ((room_search h hk).factor h.extra).mono
  intro z
  rw [Nat.mul_assoc,Chart.limit_eq,SplitPlan.midRoom,(q z).cap_eq (hk z)]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (SplitPlan.roomPos _))

def Provided.roomPrimes (h : Provided n x q) (hk : Param n x k) (ok : ∀ i, k i = (q i).plan.k) :
    Batch n x (fun i => (q i).primesFor (k i)) (fun i => SplitPlan.endRoom (q i).plan) :=
  (pool_work h.bound (h.cap hk).span).grow (room_primes (q := q) (k := k) h.bound.poly
    ok)

namespace Layout

variable
    {L p : I → Nat} {W : I → Weights} {l : I → List Nat} {off : I → Int}

def roomPrepare (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (pos : ∀ z, 0 < L z) (r t : Nat) (hf : Known n x off) :
    let v := fun z => (a z).pack (L z) (W z) r t
    Work n x v (fun z => SplitPlan.room (a z).q.plan) ×
    Ready n (fun z => (x z,v z)) (fun z => (a z).probe (L z) (W z) r t (off z)) ×
    Known n (fun z => (x z,v z)) (fun z => (a z).code) := by
  obtain ⟨a₁,s₁⟩ := h.data.X.keyedRoom h.data.plan hl hw pos
  obtain ⟨a₂,s₂⟩ := h.data.Y.keyedRoom h.data.plan hl hw pos
  obtain ⟨a₃,s₃⟩ := h.data.Z.keyedRoom h.data.plan hl hw pos
  obtain ⟨a₄,s₄⟩ := h.data.X.powerRoom h.data.plan r
  obtain ⟨a₅,s₅⟩ := h.data.Y.powerRoom h.data.plan t
  let v := fun z => (a z).pack (L z) (W z) r t
  have hy := (Fast.id (n := n) (fun z => (x z,v z))).snd
  have hg := hy.snd
  exact ⟨h.roomCode.both (a₁.both (a₂.both (a₃.both (a₄.both a₅)))),
    ⟨h.m.attach _,h.data.plan.left.attach _,h.data.plan.right.attach _,h.data.plan.xRank.attach _,
      h.suffix.attach _,h.k.attach _,h.t.attach _,h.width.attach _,
      ⟨hg.fst,s₁⟩,⟨hg.snd.fst,s₂⟩,⟨hg.snd.snd.fst,s₃⟩,⟨hg.snd.snd.snd.fst,s₄⟩,
      ⟨hg.snd.snd.snd.snd,s₅⟩,hf.attach _⟩,hy.fst.see (.matrix h.m.poly h.t.poly)⟩


end Layout
end MSSC
