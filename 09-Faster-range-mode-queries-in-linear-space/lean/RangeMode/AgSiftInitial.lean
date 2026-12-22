module

public import RangeMode.AgFormatSplit

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Format)
open Thin Probe Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Format}
  {S : I → Deep.Mask} {j n s t : I → Nat}

theorem row_short (p : Format) (S : Deep.Mask) (j : Nat) :
    (Sift.row p.n S j).length≤p.n :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem Codec.rowBudget (h : Codec e a p) (S : I → Deep.Mask) (j : I → Nat) (i : I) :
    1+((Sift.initial (p i) (S i)) (j i)).length≤(a i).Z^15 := by
  have hs := Nat.le_trans (cut_count (p i) (Sift.row (p i).n (S i) (j i)))
    (Nat.le_trans (row_short ..) (h.nLimit i))
  exact Nat.le_trans (by omega : 1+(cutList (p i) (Sift.row (p i).n (S i) (j i))).length≤
    8*(a i).Z^11+1) (Nat.le_trans (factorZ (a i) (Nat.le_refl _)) ((a i).power (by decide)))

theorem Bits.row (p : Bits e (fun i => n i*s i) S)
    (hw : Word e (fun i => n i*s i)) (hj : Know e j) (hi : ∀ i, j i<n i) (hs : Know e s) :
    Produces e (fun i => Sift.row (s i) (S i) (j i)) s (fun _ => 0) := by
  have ht i := Nat.mul_le_mul_right (s i) (hi i)
  simp only [Nat.succ_mul] at ht
  have hk := hj.mul hs (hw.le (fun i => by have := ht i; omega))
  have hh : Bits e s (fun i k => S i (j i*s i+k)) := by
    constructor
    intro J g f x hf hx hl
    have hu i : j (f i)*s (f i)+x i<n (f i)*s (f i) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hl i) _) (ht _)
    exact p.get hf ((hk.pull hf).add hx ((hw.pull hf).le
      (fun i => Nat.le_of_lt (hu i)))) hu
  exact hh.select hs _

theorem Codec.initialRow (h : Codec e a p) (hn : Word e (fun i => n i*(p i).n))
    (hv : Bits e (fun i => n i*(p i).n) S) (hj : Know e j) (hi : ∀ i, j i<n i) :
    Writes e (fun i => Sift.width (Sift.initial (p i) (S i)) (j i))
      (fun i => Packed.Plan.record (Sift.initial (p i) (S i) (j i)))
      (fun i => (a i).Z^15) (fun i => 2*(p i).n+1) := by
  have hz := hv.row hn hj hi h.n
  have hm i := Nat.le_trans (h.nLimit i) ((a i).power (by decide : 11≤15))
  have hu i := row_short (p i) (S i) (j i)
  apply (Writes.mono hz (u:=fun i => (a i).Z^15) hm).usingTable (b:=fun _ => 0)
  · intro i; dsimp only; have := hu i; omega
  · intro i; dsimp only; have := hu i; omega
  · exact fun i => Nat.le_trans (hu i) (hm i)
  · exact h.rowBudget S j
  exact fun hf hc => (h.pull hf).record hc.list (fun _ => hu _) _

def siftLength (n : Nat) (p : Format) (S : Deep.Mask) :=
  storage n (Sift.width (Sift.initial p S))

theorem Codec.initial (h : Codec e a p) (hn : Know e n) (hw : Word e (fun i => n i*(p i).n))
    (hv : Bits e (fun i => n i*(p i).n) S) :
    Writes e (fun i => siftLength (n i) (p i) (S i))
      (fun i => Sift.write (n i) (Sift.initial (p i) (S i)))
      (fun i => steps (n i) ((a i).Z^15)) (fun i => 2*(p i).n+1) := by
  have hp : Pieces e n (fun i => Sift.width (Sift.initial (p i) (S i)))
      (fun i j => Packed.Plan.record (Sift.initial (p i) (S i) j))
      (fun i _ => (a i).Z^15) (fun i => 2*(p i).n+1) :=
    fun _ _ _ _ hf hj hi => (h.pull hf).initialRow (hw.pull hf) (hv.pull hf) hj hi
  apply (hp.assemble hn).mono
  intro i; rw [total_const,steps,Nat.mul_add,Nat.mul_one,Nat.add_comm]; exact Nat.le_refl _

end RangeMode.AG
