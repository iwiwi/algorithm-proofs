module

public import RangeMode.AgRawData

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Balance

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Table} {j k d : I → Nat}

structure GameBoard (e : Env I) (a : I → Band.Params) (p : I → Table) : Prop
    extends Scalars e a where
  req : ∀ i, (p i).requests=issueCount (a i)
  rounds : ∀ i, (p i).rounds=(a i).bins.groups
  cap : ∀ i, (p i).cap=(a i).Z^4
  options : ∀ i, (p i).choices≤(a i).Z^6
  count : Know e (fun i => (p i).choices)
  fits : ∀ i, (p i).Fits

theorem GameBoard.pull (h : GameBoard e a p) (hf : Refines e g f) :
    GameBoard g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.req _,fun _ => h.rounds _,fun _ => h.cap _,
    fun _ => h.options _,h.count.pull hf,fun _ => h.fits _⟩

theorem GameBoard.requests (h : GameBoard e a p) : Know e (fun i => (p i).requests) :=
  h.issues.congr (fun i => (h.req i).symm)

theorem GameBoard.length (h : GameBoard e a p) : Know e (fun i => (p i).rounds) :=
  h.bins.groups.congr (fun i => (h.rounds i).symm)

theorem GameBoard.roundLimit (h : GameBoard e a p) (i : I) : (p i).rounds≤(a i).B := by
  rw [h.rounds]; exact (a i).bins.count_le

theorem GameBoard.reqLimit (h : GameBoard e a p) (i : I) : (p i).requests≤(a i).W := by
  rw [h.req]; exact issue_space _

theorem GameBoard.roomFor (h : GameBoard e a p) (i : I) :
    (p i).game.r*(1+3*(p i).game.t)<2^(4*(a i).L) := by
  change (p i).requests*(1+3*(p i).rounds)<_
  rw [h.req,h.rounds]; exact (a i).count

theorem GameBoard.capacity (h : GameBoard e a p) (i : I) :
    4*(a i).L*(p i).game.c≤(a i).B := by
  change 4*(a i).L*(4*((p i).cap+1))≤_
  rw [h.cap,←(a i).binsZ]; exact (a i).capacityAF

theorem GameBoard.cN (h : GameBoard e a p) (i : I) :
    (p i).game.c≤(a i).N := by
  have hl : 0<(a i).L := by
    have := (a i).big; have := (a i).ord; unfold Band.Params.L; omega
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hl))
    (Nat.le_trans (h.capacity i) (Nat.le_trans (a i).BQ (a i).QN))

theorem GameBoard.maximum (h : GameBoard e a p) : Know e (fun i => (p i).game.c) := by
  have hu := ((h.Zpow 4 (by decide)).addr.add h.room.one.addr h.room)
  exact (((Addr.literal h.room 4).mul hu h.room).congr
    (fun i => by change _ = 4*((p i).cap+1); rw [h.cap])).know (h.nat h.cN)

theorem GameBoard.rateN (h : GameBoard e a p) (i : I) {j k : Nat}
    (hj : j≤(p i).rounds) (hk : k<(p i).requests) :
    rate (p i).game.c ((p i).game.state j k)≤(a i).N^4 := by
  have hr := Game.rate_le (Table.fair (h.fits i)) hk hj
  have hb := Nat.mul_le_mul_left (p i).requests
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hj) 1)
  have hw := Nat.le_of_lt (h.roomFor i)
  rw [Nat.mul_comm 4, Nat.pow_mul] at hw
  exact Nat.le_trans hr (Nat.le_trans hb hw)

theorem GameBoard.stateN (h : GameBoard e a p) (i : I) {j k : Nat}
    (hj : j≤(p i).rounds) (hk : k<(p i).requests) :
    (p i).game.state j k≤(a i).N :=
  Nat.le_trans (Nat.le_of_lt (Game.excess (Table.fair (h.fits i)) hk hj (h.roomFor i)))
    (Nat.le_trans (h.capacity i) (Nat.le_trans (a i).BQ (a i).QN))

end RangeMode.AG
