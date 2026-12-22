module
public import Planar.SOverlayTable

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece Credit
open scoped Classical
variable {W : Nat}

theorem Shore.effort_le (a : Shore) (p : a.Selection) : a.effort p ≤ a.effort a.blank := by
  have h : a.massOf a.blank = 0 := by
    have v : (fun u => a.ix.count (a.blank u)) = fun _ => 0 :=
      funext fun _ => by apply a.ix.zero;exact fun _ x => x
    rw [Shore.massOf,v,total_const,Nat.zero_mul]
  unfold effort credit
  rw [h]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))

def District.empty (a : District) : a.Selection := fun j => (a.shore j).blank

theorem District.maximum (a : District) (p : a.Selection) :
    a.wallet p ≤ a.wallet a.empty :=
  total_le _ _ _ fun j _ => (a.shore j).effort_le (p j)

/-- Static information of a top child. -/
structure Tile (W : Nat) where
  s : Site
  ladder : Ladder W s (7+1)
  z : Nat
  pos : 0 < z

namespace Tile
variable (t : Tile W)
abbrev D := t.s.p.D
abbrev Weight := t.s.Weight
abbrev legal := t.s.legal
abbrev branch := t.ladder.branch
def district (w : t.Weight) (l : t.legal w) : District :=
  ⟨t.branch.deck W w l,t.z,t.pos⟩

def limit :=
  let d := t.district (fun _ => 0) (fun _ => Nat.zero_le _)
  d.wallet d.empty

theorem ceiling (w : t.Weight) (l : t.legal w) :
    (t.district w l).wallet (t.district w l).empty = t.limit := rfl

def rate := t.z^15 + (t.limit / t.z^2 + 1)
theorem length : 0 < t.z^2 := Nat.pow_pos t.pos

theorem installment : t.z^17 + t.limit ≤ t.rate * t.z^2 := by
  rw [rate,Nat.add_mul,←Nat.pow_add,Nat.mul_comm _ (t.z^2)]
  exact Nat.add_le_add_left (Nat.le_of_lt (Nat.lt_mul_div_succ t.limit t.length)) _

theorem rate_le : t.z^2*t.rate ≤ t.z^17 + (t.limit+t.z^2) := by
  rw [rate,Nat.mul_add,←Nat.pow_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ (t.limit / _)]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.div_mul_le_self ..) _) _

end Tile

structure Epoch (t : Tile W) where
  w : t.Weight
  hi : t.Weight
  legal : t.legal hi
  le : ∀ e, w e ≤ hi e
  L : List t.D
  same : ∀ e, e ∉ L → w e = hi e
  short : L.length < t.z^2
  p : (t.district hi legal).Selection
  ok : (t.district hi legal).Capped p

namespace Epoch
variable {t : Tile W} (a : Epoch t)

abbrev d := t.district a.hi a.legal
theorem valid : t.legal a.w := fun e => Nat.le_trans (a.le e) (a.legal e)
def overlay : Overlay := ⟨a.d,a.w,a.le,t.s.dart,t.s.one,a.L,a.same,Nat.le_of_lt a.short⟩
def credit := a.d.wallet a.p + t.rate * a.L.length
def bases := pair (t.ladder.base a.hi) (t.ladder.base a.w)
def list := pair (nat a.L.length) (seq (fun e => nat (t.s.dart e)) a.L)
def frames := pair a.bases a.list
def save := pair a.frames (pair (a.d.store a.p) a.overlay.data)

theorem cap : a.credit ≤ t.limit + (t.z^17 + (t.limit+t.z^2)) := by
  have h := a.d.maximum a.p
  rw [Tile.ceiling] at h
  exact Nat.add_le_add h (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt a.short))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) t.rate_le))

end Epoch

def Tile.fresh (t : Tile W) (w : t.Weight) (h : t.legal w) : Epoch t :=
  ⟨w,w,h,fun _ => Nat.le_refl _,[],fun _ _ => rfl,t.length,
   (t.district w h).start,(t.district w h).capped⟩

theorem Tile.initial (t : Tile W) (w : t.Weight) (h : t.legal w) :
    (t.fresh w h).credit ≤ t.limit := by
  change (t.district w h).wallet _ + t.rate*0 ≤ _
  rw [Nat.mul_zero,Nat.add_zero,←t.ceiling w h]
  exact District.maximum ..

end Planar.SCPU
