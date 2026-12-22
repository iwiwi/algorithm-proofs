module

public import RangeMode.SweepSpace
public import RangeMode.ThinnerQuery

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

def delay (s : Screen) := 8*s.r
def trouble (s : Screen) (P : Prefixes) (g h : Nat) :=
  s.a.bad P s.B g h || (s.z.row P s.delay).E g h

def backupWidth (s : Screen) (P : Prefixes) (g h : Nat) :=
  1 + bit (s.trouble P g h)*(s.a.b.M*s.a.b.M)

def backupBlock (s : Screen) (P : Prefixes) (g h : Nat) : Mem :=
  append 1 (fun _ => bit (s.trouble P g h))
    (pack s.a.b.M fun i j => Directory.champion
      (score P (pair s.a.b.M g i) (pair s.a.b.M h j)) s.a.b.p.D)

def backupRowSize (s : Screen) (P : Prefixes) (g : Nat) := storage s.a.b.p.G (s.backupWidth P g)
def backupRow (s : Screen) (P : Prefixes) (g : Nat) :=
  assemble s.a.b.p.G (s.backupWidth P g) (s.backupBlock P g)
def extra (s : Screen) (P : Prefixes) := storage s.a.b.p.G (s.backupRowSize P)
def backupWrite (s : Screen) (P : Prefixes) :=
  assemble s.a.b.p.G (s.backupRowSize P) (s.backupRow P)

def check (s : Screen) (m : Mem) (i j : Nat) : Work (Option Nat) :=
  let u := atIndex s.a.b.p.G (atIndex s.a.b.p.G m (s.a.b.anchor i)) (s.a.b.anchor j)
  if u 0 = 0 then ⟨none,32⟩
  else ⟨some (view (view u 1) ((i%s.a.b.M)*s.a.b.M) (j%s.a.b.M)).toNat,64⟩

theorem check_time (s : Screen) (m : Mem) (i j : Nat) : (s.check m i j).time ≤ 64 := by
  dsimp only [check]; split <;> simp

theorem check_ok {s : Screen} {P : Prefixes} {i j : Nat} {m : Mem}
    (hm : Agrees (s.extra P) m (s.backupWrite P)) (hi : i < s.a.b.Q) (hj : j < s.a.b.Q) :
    match (s.check m i j).val with
    | none => s.trouble P (s.a.b.anchor i) (s.a.b.anchor j) = false
    | some x => ∀ k < s.a.b.p.D, score P i j k ≤ score P i j x := by
  have h := index_ok (index_ok hm (Frame.anchor_lt hi)) (Frame.anchor_lt hj)
  have he := left_part h
  dsimp only [check]
  rw [he 0 (by decide)]
  cases hf : s.trouble P (s.a.b.anchor i) (s.a.b.anchor j) with
  | false => rfl
  | true =>
    have hb := right_part h
    rw [hf,show bit true = 1 by rfl,Nat.one_mul] at hb
    simp only [ite_eq_right (by decide : (↑(bit true) : Int) ≠ 0)]
    rw [pack_at hb (Nat.mod_lt i s.a.b.hm) _ (Nat.mod_lt j s.a.b.hm)]
    simp only [Frame.anchor,Rule.pair_eta,Int.toNat_natCast]
    exact (Directory.champion_spec s.a.dp _).2

theorem row_equal (s : Screen) (P : Prefixes) (g : Nat) :
    s.backupRowSize P g = 2*s.a.b.p.G + s.a.b.M^2*weight s.a.b.p.G (s.trouble P g) := by
  unfold backupRowSize storage
  have he : s.backupWidth P g = fun h => 1 + s.a.b.M^2 * bit (s.trouble P g h) := by
    funext h; rw [backupWidth,Nat.pow_two,Nat.mul_comm (bit _)]
  rw [he,total_add,total_const,total_scale,weight,Nat.mul_one]
  omega

theorem space_eq (s : Screen) (P : Prefixes) :
    s.extra P = s.a.b.p.G + (s.a.b.p.G*(2*s.a.b.p.G) +
      s.a.b.M^2*sumMask s.z.G s.z.G (s.trouble P)) := by
  rw [extra,storage,total_congr (fun g _ => s.row_equal P g),total_add,total_const,total_scale]
  rfl

end Screen

end RangeMode.Sweep
