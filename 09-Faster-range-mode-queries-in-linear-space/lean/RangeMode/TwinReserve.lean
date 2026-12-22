module

public import RangeMode.TwinPatch

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

def backupWidth (s : Grid) (P : Prefixes) (g h : Nat) :=
  1 + bit (s.lost P g h)*(s.a.b.M*s.a.b.M)

def backupBlock (s : Grid) (P : Prefixes) (g h : Nat) : Mem :=
  append 1 (fun _ => bit (s.lost P g h))
    (pack s.a.b.M fun i j => Directory.champion
      (score P (pair s.a.b.M g i) (pair s.a.b.M h j)) s.a.b.p.D)

def backupRowSize (s : Grid) (P : Prefixes) (g : Nat) := storage s.a.b.p.G (s.backupWidth P g)
def backupRow (s : Grid) (P : Prefixes) (g : Nat) :=
  assemble s.a.b.p.G (s.backupWidth P g) (s.backupBlock P g)
def extra (s : Grid) (P : Prefixes) := storage s.a.b.p.G (s.backupRowSize P)
def backupWrite (s : Grid) (P : Prefixes) :=
  assemble s.a.b.p.G (s.backupRowSize P) (s.backupRow P)

def check (s : Grid) (m : Mem) (i j : Nat) : Work (Option Nat) :=
  let u := atIndex s.a.b.p.G (atIndex s.a.b.p.G m (s.a.b.anchor i)) (s.a.b.anchor j)
  if u 0 = 0 then ⟨none,32⟩
  else ⟨some (view (view u 1) ((i%s.a.b.M)*s.a.b.M) (j%s.a.b.M)).toNat,64⟩

theorem check_time (s : Grid) (m : Mem) (i j : Nat) : (s.check m i j).time ≤ 64 := by
  dsimp only [check]; split <;> simp

theorem check_ok {s : Grid} {P : Prefixes} {i j : Nat} {m : Mem}
    (hm : Agrees (s.extra P) m (s.backupWrite P)) (hi : i < s.a.b.Q) (hj : j < s.a.b.Q) :
    match (s.check m i j).val with
    | none => s.lost P (s.a.b.anchor i) (s.a.b.anchor j) = false
    | some x => ∀ k < s.a.b.p.D, score P i j k ≤ score P i j x := by
  have h := index_ok (index_ok hm (Frame.anchor_lt hi)) (Frame.anchor_lt hj)
  have he := left_part h
  dsimp only [check]
  rw [he 0 (by decide)]
  cases hf : s.lost P (s.a.b.anchor i) (s.a.b.anchor j) with
  | false => rfl
  | true =>
    have hb := right_part h
    rw [hf,show bit true = 1 by rfl,Nat.one_mul] at hb
    simp only [ite_eq_right (by decide : (↑(bit true) : Int) ≠ 0)]
    rw [pack_at hb (Nat.mod_lt i s.a.b.hm) _ (Nat.mod_lt j s.a.b.hm)]
    simp only [Frame.anchor,Rule.pair_eta,Int.toNat_natCast]
    exact (Directory.champion_spec s.a.dp _).2

theorem row_equal (s : Grid) (P : Prefixes) (g : Nat) :
    s.backupRowSize P g = 2*s.a.b.p.G + s.a.b.M^2*weight s.a.b.p.G (s.lost P g) := by
  unfold backupRowSize storage
  have he : s.backupWidth P g = fun h => 1 + s.a.b.M^2 * bit (s.lost P g h) := by
    funext h; rw [backupWidth,Nat.pow_two,Nat.mul_comm (bit _)]
  rw [he,total_add,total_const,total_scale,weight,Nat.mul_one]
  omega

theorem space_eq (s : Grid) (P : Prefixes) :
    s.extra P = s.a.b.p.G + (s.a.b.p.G*(2*s.a.b.p.G) +
      s.a.b.M^2*sumMask s.G s.G (s.lost P)) := by
  rw [extra,storage,total_congr (fun g _ => s.row_equal P g),total_add,total_const,total_scale]
  rfl

end Grid

end RangeMode.Twin
