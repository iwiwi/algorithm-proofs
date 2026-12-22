module

public import RangeMode.Bulk

@[expose] public section

/-! Explicit integral dimensions. G and the tile dimensions are
constants. Powers in the packet length can be enormous, so the proofs
are symbolic and do not expand them into unary numerals. -/
namespace RangeMode.Bulk
open Rule Thin

structure Core where
  m : Nat
  x : Nat
  y : Nat
  hr : rowSize m = 2^x
  hc : colSize m = 2^y
  ratio : common m * 2^1024 ≤ privateCount m

def ofPlan (p : Plan) (he : 16*p.H = 1024) : Core :=
  ⟨p.m, p.z+p.m, 2*p.m, p.rowPower, p.colPower, by
    rw [← he]; exact Nat.le_of_eq p.ratio⟩

def standard : Core := ofPlan ⟨0,64,0,by decide⟩ (by decide)

namespace Core

def G (c : Core) := 2*(c.x+c.y+1)
def h (c : Core) := 256*c.G
def beta (c : Core) (i : Nat) := (i+1)*c.h-16*c.G
def M (c : Core) := (count c.m)^c.h
def U (c : Core) := (c.x+c.y+1)*c.h + (c.beta c.x + c.beta c.y)*c.M
def unit (c : Core) := 8*c.G*c.U
def K (c : Core) (J : Nat) := 8*c.G*J
def GJ (c : Core) (J : Nat) := c.G*c.K J
def depth (c : Core) (J : Nat) := c.h*c.K J

theorem G_pos (c : Core) : 0 < c.G := by unfold G; omega
theorem h_pos (c : Core) : 0 < c.h := Nat.mul_pos (by decide) c.G_pos
theorem U_pos (c : Core) : 0 < c.U :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) c.h_pos) (Nat.le_add_right _ _)
theorem unit_pos (c : Core) : 0 < c.unit :=
  Nat.mul_pos (Nat.mul_pos (by decide) c.G_pos) c.U_pos

theorem beta_eq (c : Core) (i : Nat) : 16*c.G + c.beta i = (i+1)*c.h := by
  have he : 16*c.G ≤ (i+1)*c.h :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 256))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
  exact Nat.add_sub_of_le he

theorem depth_eq (c : Core) (J : Nat) : c.depth J = 256*c.GJ J := by
  unfold depth h GJ; rw [Nat.mul_assoc]

theorem exp_bound {c : Core} {i : Nat} (hi : i ≤ c.x+c.y) (J : Nat) :
    c.beta i * J ≤ 16*c.GJ J := by
  have h : 2*(i+1) ≤ c.G := by unfold G; omega
  have hb : c.beta i ≤ (i+1)*c.h := Nat.sub_le _ _
  calc
    _ ≤ (i+1)*c.h*J := Nat.mul_le_mul_right _ hb
    _ = 128*(2*(i+1))*c.G*J := by unfold Core.h; grind
    _ ≤ 128*c.G*c.G*J :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
    _ = _ := by unfold GJ K; grind

theorem overhead {c : Core} {i : Nat} (hi : i ≤ c.x+c.y) (J : Nat) :
    2^c.K J * (2^(16*c.G))^c.K J * (2^c.beta i)^J ≤ 2^(33*c.GJ J) := by
  have e := exp_bound hi J
  have hk : c.K J ≤ c.GJ J := Nat.le_mul_of_pos_left _ c.G_pos
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,Nat.mul_assoc]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold GJ at *
  omega

theorem switched (t : Nat) :
    leaves (256*t) t ≤ 2^(13*t) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (leaves_blocks (q := 3072) (by decide) (by decide) _)
    (Nat.pow_le_pow_left (by decide) _)

theorem sides {c : Core} {i : Nat} (hi : i ≤ c.x+c.y) (J : Nat) :
    i*c.depth J ≤ c.unit*J := by
  have he : i*c.h ≤ c.U := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hi)) (Nat.le_add_right _ _)
  calc
    _ = (i*c.h)*c.K J := (Nat.mul_assoc _ _ _).symm
    _ ≤ c.U*c.K J := Nat.mul_le_mul_right _ he
    _ = _ := by unfold K unit; ac_rfl

theorem enough {c : Core} {i : Nat} (hi : c.beta i ≤ c.beta c.x + c.beta c.y)
    (J : Nat) : c.depth J + c.beta i*c.M*c.K J ≤ c.unit*J := by
  have ht : c.h ≤ (c.x+c.y+1)*c.h := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he : c.h + c.beta i*c.M ≤ c.U := Nat.add_le_add ht (Nat.mul_le_mul_right _ hi)
  rw [depth,← Nat.add_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ he) (Nat.le_of_eq (by unfold K unit; ac_rfl))

theorem side_dim {c : Core} {i : Nat} {T : Tile} (hx : T.R = 2^i) (hd : T.D = 2) :
    (T.grouped c.h).R * (T.grouped c.h).D = 2^(16*c.G) * 2^c.beta i := by
  change T.R^c.h * T.D^c.h = _
  rw [hx,hd,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,c.beta_eq,Nat.add_mul,Nat.one_mul]

def side (c : Core) (T : Tile) (i J B : Nat) (hx : T.R = 2^i) (hd : T.D = 2) : Index :=
  ⟨T.grouped c.h,2^c.beta i,2^(16*c.G),c.K J,J,
    2^(B-c.depth J-c.beta i*c.M*c.K J),Nat.pow_pos (by decide),side_dim hx hd,
    Nat.pow_pos (by decide)⟩

theorem side_lanes {c : Core} {T : Tile} {i J B : Nat} (hx : T.R = 2^i)
    (hd : T.D = 2) (hm : T.M = count c.m) (hi : c.beta i ≤ c.beta c.x + c.beta c.y)
    (hb : c.unit*J ≤ B) :
    (c.side T i J B hx hd).lanes = 2^(B-c.depth J) := by
  have he := Nat.le_trans (enough hi J) hb
  have hw : (c.side T i J B hx hd).width = 2^(c.beta i*c.M*c.K J) := by
    change (((T.grouped c.h).base (2^c.beta i) _).Z)^c.K J = _
    exact (congrArg (· ^ c.K J) (Tile.base_Z (T.grouped c.h) (r := 2^c.beta i) (Nat.pow_pos (by decide)))).trans (by
      change ((2^c.beta i)^(T.M^c.h))^_ = _
      rw [hm,← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc]; rfl)
  rw [Index.lanes,hw]
  change 2^(B-c.depth J-c.beta i*c.M*c.K J) * _ = _
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]

def make (c : Core) (L B J : Nat) (hb : c.unit*J ≤ B) : Product where
  m := c.m
  r := 2^(L-c.x*c.depth J)
  c := 2^(L-c.y*c.depth J)
  s := c.GJ J
  h := c.h
  k := c.K J
  z := 2^(B-c.depth J)
  A := c.side (left c.m) c.x J B c.hr rfl
  B := c.side (right c.m) c.y J B c.hc rfl
  aTile := rfl
  bTile := rfl
  ak := rfl
  bk := rfl
  az := side_lanes _ _ rfl (Nat.le_add_right _ _) hb
  bz := side_lanes _ _ rfl (Nat.le_add_left _ _) hb

theorem make_dims {c : Core} {L B J : Nat} (hl : c.unit*J ≤ L) (hb : c.unit*J ≤ B) :
    let P := c.make L B J hb
    P.n = 2^L ∧ P.w = 2^L ∧ P.d = 2^B := by
  have hx := Nat.le_trans (sides (c := c) (Nat.le_add_right _ _) J) hl
  have hy := Nat.le_trans (sides (c := c) (Nat.le_add_left _ _) J) hl
  have hd := Nat.le_trans (enough (c := c) (i := c.x) (Nat.le_add_right _ _) J) hb
  intro P
  change 2^(L-c.x*c.depth J)*rowSize c.m ^ c.depth J = _ ∧
    2^(L-c.y*c.depth J)*colSize c.m ^ c.depth J = _ ∧
    2^c.depth J * 2^(B-c.depth J) = _
  rw [c.hr,c.hc,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
    Nat.sub_add_cancel hx,Nat.sub_add_cancel hy,Nat.add_sub_of_le (by omega)]
  exact ⟨rfl,rfl,rfl⟩

end Core
end RangeMode.Bulk
