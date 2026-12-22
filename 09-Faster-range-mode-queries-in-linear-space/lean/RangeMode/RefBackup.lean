module

public import RangeMode.RefGraph

@[expose] public section

namespace RangeMode.Ref
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Core

def bad (a : Core) (P : Prefixes) (B : Nat) := (a.graph P).flag a.b.Z B

def escape (a : Core) (P : Prefixes) (g h : Nat) :=
  weight a.b.p.D (fun k => a.free P g k && (a.graph P).edge g h k)

theorem thin {a : Core} {P : Prefixes} {B g h : Nat}
    (hf : a.bad P B g h = false) : a.escape P g h ≤ B :=
  Nat.le_of_not_gt (fun h => Bool.eq_false_iff.mp hf (decide_eq_true h))

def width (a : Core) (P : Prefixes) (B g h : Nat) :=
  1 + bit (a.bad P B g h)*(a.b.M*a.b.M)

def block (a : Core) (P : Prefixes) (B g h : Nat) : Mem :=
  append 1 (fun _ => bit (a.bad P B g h))
    (pack a.b.M fun i j => Directory.champion
      (score P (pair a.b.M g i) (pair a.b.M h j)) a.b.p.D)

def rowSize (a : Core) (P : Prefixes) (B g : Nat) := storage a.b.p.G (a.width P B g)
def row (a : Core) (P : Prefixes) (B g : Nat) :=
  assemble a.b.p.G (a.width P B g) (a.block P B g)
def space (a : Core) (P : Prefixes) (B : Nat) := storage a.b.p.G (a.rowSize P B)
def write (a : Core) (P : Prefixes) (B : Nat) :=
  assemble a.b.p.G (a.rowSize P B) (a.row P B)

def check (a : Core) (m : Mem) (i j : Nat) : Work (Option Nat) :=
  let u := atIndex a.b.p.G (atIndex a.b.p.G m (a.b.anchor i)) (a.b.anchor j)
  if u 0 = 0 then ⟨none,32⟩
  else ⟨some (view (view u 1) ((i%a.b.M)*a.b.M) (j%a.b.M)).toNat,64⟩

theorem check_time (a : Core) (m : Mem) (i j : Nat) : (a.check m i j).time ≤ 64 := by
  dsimp only [check]; split <;> simp

theorem check_ok {a : Core} {P : Prefixes} {B i j : Nat} {m : Mem}
    (hm : Agrees (a.space P B) m (a.write P B)) (hi : i < a.b.Q) (hj : j < a.b.Q) :
    match (a.check m i j).val with
    | none => a.escape P (a.b.anchor i) (a.b.anchor j) ≤ B
    | some x => ∀ k < a.b.p.D, score P i j k ≤ score P i j x := by
  have h := index_ok (index_ok hm (Frame.anchor_lt hi)) (Frame.anchor_lt hj)
  have he := left_part h
  dsimp only [check]
  rw [he 0 (by decide)]
  cases hf : a.bad P B (a.b.anchor i) (a.b.anchor j) with
  | false => exact thin hf
  | true =>
    have hb := right_part h
    rw [hf,show bit true = 1 by rfl,Nat.one_mul] at hb
    simp only [ite_eq_right (by decide : (↑(bit true) : Int) ≠ 0)]
    rw [pack_at hb (Nat.mod_lt i a.b.hm) _ (Nat.mod_lt j a.b.hm)]
    simp only [Frame.anchor,Rule.pair_eta,Int.toNat_natCast]
    exact (Directory.champion_spec a.dp _).2

theorem row_equal (a : Core) (P : Prefixes) (B g : Nat) :
    a.rowSize P B g = 2*a.b.p.G + a.b.M^2*weight a.b.p.G (a.bad P B g) := by
  unfold rowSize storage
  have he : a.width P B g = fun h => 1 + a.b.M^2 * bit (a.bad P B g h) := by
    funext h; rw [width,Nat.pow_two,Nat.mul_comm (bit _)]
  rw [he,total_add,total_const,total_scale,weight,Nat.mul_one]
  omega

theorem space_eq (a : Core) (P : Prefixes) (B : Nat) :
    a.space P B = a.b.p.G + (a.b.p.G*(2*a.b.p.G) +
      a.b.M^2*(a.graph P).failures a.b.Z B) := by
  rw [space,storage,total_congr (fun g _ => a.row_equal P B g),total_add,total_const,total_scale]
  rfl

end Core

end RangeMode.Ref
