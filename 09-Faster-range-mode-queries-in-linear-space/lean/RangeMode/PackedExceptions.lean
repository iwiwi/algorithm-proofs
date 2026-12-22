module

public import RangeMode.PackedScan

@[expose] public section

namespace RangeMode.Packed.Plan
open Thin Digits Probe Directory

def exceptions (z : Plan) (P : Prefixes) :=
  selected (z.Q*z.Q) fun x => z.flagged P (x/z.Q) (x%z.Q)

theorem ex_count {z : Plan} {P : Prefixes} (h : z.Counts P) :
    (z.exceptions P).length ≤ 17*z.core := by
  rw [exceptions,selected_length,Corner.grid_total]
  apply Nat.le_trans _ (flagged_bound h)
  apply total_le; intro i _
  apply total_le; intro j hj
  rw [pair_fst hj,pair_snd hj]
  exact Nat.le_refl _

theorem ex_mem {z : Plan} {P : Prefixes} {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) :
    pair z.Q i j ∈ z.exceptions P ↔ z.flagged P i j = true := by
  rw [exceptions,selected_mem,pair_fst hj,pair_snd hj,and_iff_right (pair_lt hi hj)]

def marked (z : Plan) (P : Prefixes) := Directory.sorted (z.exceptions P)
def reserve (z : Plan) := 17*z.core
def dirSpace (z : Plan) := (1+z.reserve)+z.reserve

def dir (z : Plan) (P : Prefixes) : Mem :=
  let xs := z.marked P
  append (1+z.reserve) (record xs) (fun u =>
    let x := xs[u]?.getD 0
    (champion (score P (x/z.Q) (x%z.Q)) z.D : Nat))

def ids (m : Mem) : List Nat :=
  List.ofFn (fun i : Fin (m 0).toNat => (m (1+i.val)).toNat)

theorem ids_eq {xs : List Nat} {m : Mem} {w : Nat}
    (h : Agrees (1+w) m (record xs)) (hw : xs.length ≤ w) : ids m = xs := by
  apply List.ext_getElem
  · rw [ids,List.length_ofFn,rec_len h]
  intro i _ hi
  simp only [ids,List.getElem_ofFn]
  exact rec_elem h hw hi

def fixup (z : Plan) (m : Mem) (i j : Nat) : Work (Option Nat) :=
  let q := Directory.find (ids m) (pair z.Q i j) (2*z.a+5)
  ⟨q.val.map (fun u => (view m (1+z.reserve) u).toNat),q.time+32⟩

theorem fixup_time (z : Plan) (m : Mem) (i j : Nat) :
    (z.fixup m i j).time ≤ 20*z.B+124 := by
  have ht := find_time (ids m) (pair z.Q i j) (2*z.a+5)
  have hr := z.room
  dsimp only [fixup]; omega

theorem fixup_spec {z : Plan} {P : Prefixes} {m : Mem} (h : z.Counts P)
    (hm : Agrees z.dirSpace m (z.dir P)) {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) :
    match (z.fixup m i j).val with
    | none => z.flagged P i j = false
    | some k => z.Wins P i j k := by
  have hw : (z.marked P).length ≤ z.reserve := by
    simpa [marked,Directory.sorted,reserve] using ex_count h
  have hz : (z.marked P).length < 2^(2*z.a+5) := by
    apply Nat.lt_of_le_of_lt hw
    rw [reserve,Nat.pow_add,← z.nb]
    rw [Nat.mul_comm z.N]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ z.core_le)
      (Nat.mul_lt_mul_of_pos_right (by decide) z.npos)
  have hs : (z.marked P).Pairwise (· ≤ ·) := sorted_spec _
  have hf := find_spec (l := pair z.Q i j) hs hz
  simp only [dirSpace,dir] at hm
  simp only [fixup,ids_eq (left_part hm) hw]
  cases he : (Directory.find (z.marked P) (pair z.Q i j) (2*z.a+5)).val with
  | none =>
    have e := hf.1.mp he
    simpa [marked,Directory.sorted,ex_mem hi hj] using e
  | some u =>
    have hl := hf.2 _ he
    have hu := (List.getElem?_eq_some_iff.mp hl).choose
    have hx := right_part hm u (Nat.lt_of_lt_of_le hu hw)
    simp only [Option.map_some,hx,hl,Option.getD_some,pair_fst hj,pair_snd hj,
      Int.toNat_natCast]
    exact champion_spec z.dp _

end RangeMode.Packed.Plan
