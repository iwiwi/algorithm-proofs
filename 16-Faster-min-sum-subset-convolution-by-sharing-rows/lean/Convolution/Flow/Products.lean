module

public import Convolution.Flow.Restricted

@[expose] public section
set_option autoImplicit false

/-! Each leader has a separate workspace. Copies due to repeated
addresses are charged explicitly, even for singular codes. -/

namespace MSSC
namespace Frame
variable {a : Frame}

theorem addressFit (hk : a.k = a.q.plan.k) : a.t ≤ a.q.plan.k :=
  Nat.le_trans (Nat.sub_le ..) (layout hk)

theorem saved (hk : a.k = a.q.plan.k) (L : Nat) (W : Weights) (r t : Nat) (off : Int) :
    ((a.probe L W r t off).stream a.code).length ≤ a.q.plan.room*(a.m+2) := by
  rw [Probe.stream_length]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (few_reads a.q.plan a.t))
  change binom a.d a.k * (a.q.plan.filtered + 2^a.t * ((a.m+1)*2^a.m)) ≤ _
  rw [hk,Nat.mul_add,Nat.mul_comm _ a.q.plan.filtered,
    show a.m+2 = 1+(a.m+1) by omega,Nat.mul_add a.q.plan.room,Nat.mul_one]
  apply Nat.add_le_add a.q.plan.cellRoom
  apply Nat.le_trans (m := (2^a.m*binom a.d a.q.plan.k*2^a.t)*(a.m+1)) (Nat.le_of_eq (by ac_rfl))
  exact Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (binom_le ..))
      (Nat.pow_le_pow_right (by decide) (addressFit hk))) a.q.plan.bitsRoom)

end Frame

namespace Layout
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {a : I → Frame}
    {L : I → Nat} {W : I → Weights} {off : I → Int} {r t : Nat}

def _root_.MSSC.SplitPlan.leaderFee (t : SplitPlan) := min t.room t.budget

theorem prefixFee (d : SplitPlan) : 3^d.m ≤ d.leaderFee :=
  Nat.le_min.mpr ⟨d.prefixRoom,(Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) d.front_le)⟩

theorem rowsFee (d : SplitPlan) : d.rowCount*2^d.k ≤ d.leaderFee :=
  Nat.le_min.mpr ⟨d.leadRoom,Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) d.k_d))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) d.dense)⟩

def selectedWork (h : Layout n x a) (hc : Known n x (fun i => (a i).code)) :
    Batch n x (fun i => selected (a i).m (a i).q.plan.B (a i).t (a i).code)
      (fun i => (a i).q.plan.leaderFee) := by
  let l i := useful (a i).m (a i).q.plan.B
  have ha : ShortRows n l := (ShortRows.rows h.m.poly).filter _
  have hb := useful_work h.m h.data.plan.right
  have he : Within n (fun i => mass (l i) (fun _ => 2^(a i).t))
      (fun i => (a i).q.plan.leaderFee) := by
    apply Within.by_le
    intro i
    simp only [mass_const,l,useful_card]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Frame.addressFit (h.ok i)))) (rowsFee _)
  exact ((hb.grow (.by_le fun _ => prefixFee _)).select
    (f := fun i => leads (a i).code (a i).t) (w := fun i _ => 2^(a i).t)
    (leads_work (hc.member l) (h.t.fast.member l) (h.t.poly.reindex Sigma.fst) (ha.arg x))
    he).change (fun _ => (selection ..).symm)

theorem productRoom (h : Layout n x a) : Within n (fun i => area (a i).d (a i).width)
    (fun i => (a i).q.plan.room) := by
  apply ((Within.refl _ _).factor (h.data.bound.poly.wide h.many)).mono
  intro i
  rw [area,Frame.width,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Frame.layout (h.ok i))))
    (a i).q.plan.suffixRoom)

def samples (h : Layout n x a)
    (hr : Ready n x (fun i => (a i).probe (L i) (W i) r t (off i)))
    (hc : Known n x (fun i => (a i).code)) :
    let u := fun i => ((a i).probe (L i) (W i) r t (off i)).stream (a i).code
    Act n (fun i => (a i).q.plan.boost) x (fun i => group (u i))
      (fun i => (a i).q.plan.room) := by
  let p i := (a i).probe (L i) (W i) r t (off i)
  let l i := selected (a i).m (a i).q.plan.B (a i).t (a i).code
  let f i := (p i).samples (a i).code
  have hs : ShortRows n l := .selected h.m.poly _ _ _
  have h₀ := h.selectedWork hc
  obtain ⟨hb,sb⟩ := (hr.member l).samples (hc.member l) (hs.arg x)
  have hf := (Feeds.send hb).budget (.refl _ _) (h.productRoom.reindex Sigma.fst)
  have hd := h.dense L W r t off
  have he := Feeds.flat (b := fun i => (a i).q.plan.budget) (s := fun i => (a i).q.plan.room)
    (xs := l) (f := f) (w := fun i _ => (p i).cost) h₀ hf
    (.by_le fun _ => Nat.min_le_right _ _) (.by_le fun _ => Nat.min_le_left _ _) (hd.mono fun _ => by rw [mass_const];exact Nat.le_add_left _ _)
  apply he.group (ShortRows.flat (xs := l) (f := f) sb) h.baseSize (.by_le fun _ =>
    SplitPlan.provision _)
  exact ((Within.refl _ _).factor (h.m.poly.add (.const 2))).mono
    fun i => Frame.saved (h.ok i) (L i) (W i) r t (off i)

end Layout
end MSSC
