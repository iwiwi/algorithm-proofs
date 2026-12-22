module

public import RangeMode.CrossRestore
public import RangeMode.PackedExceptions

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe Directory

def seed (p : Grid) (A : List Nat) := p.s.selected p.Q (p.s.rowsOf A) (p.s.target p.F A)
def flag (p : Grid) (A : List Nat) := p.s.bad (p.seed A) (p.s.rowsOf A) (p.s.target p.F A)
def marked (p : Grid) (A : List Nat) :=
  Directory.sorted (Packed.selected (p.Q*p.Q) fun x => p.flag A (x/p.Q) (x%p.Q))

def reserve (p : Grid) := p.Q*(p.s.B*p.Y)

theorem extent (p : Grid) : p.Q*p.s.B ≤ p.reserve :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ p.pos)

def block (p : Grid) := 1+p.reserve
def dirSpace (p : Grid) := p.block+(p.reserve+p.reserve)
def depth (p : Grid) := p.reserve.log2+1

structure Funded (p : Grid) : Prop where
  pow : p.s.N = 2^p.s.N.log2
  size : p.Q*p.s.credit ≤ p.s.B*p.Y*p.s.R
  fits : p.reserve + p.s.m + p.F + p.s.U ≤ p.s.C
  speed : p.depth ≤ p.s.B
  room : 2*p.a+1 ≤ p.s.B

theorem ready {p : Grid} {A : List Nat} (h : p.Funded) (hn : A.length < p.reserve) :
    p.s.Ready p.Q (p.s.rowsOf A) (p.s.target p.F A) p.Y := by
  refine ⟨h.pow,h.size,?_⟩
  intro i _ j _ k hk
  obtain ⟨hi,hr⟩ := Spec.row_bound hk A i
  have := h.fits
  unfold Spec.target
  omega

theorem marked_bound {p : Grid} {A : List Nat} (h : p.Funded) (hn : A.length < p.reserve) :
    (p.marked A).length ≤ p.reserve := by
  rw [marked,Directory.sorted,List.length_mergeSort,selected_length,Corner.grid_total]
  apply Nat.le_trans _ (Spec.world_bad (ready h hn))
  apply total_le; intro i _
  apply total_le; intro j hj
  rw [pair_fst hj,pair_snd hj]
  exact Nat.le_refl _

theorem marked_mem {p : Grid} {A : List Nat} {i j : Nat} (hi : i < p.Q) (hj : j < p.Q) :
    pair p.Q i j ∈ p.marked A ↔ p.flag A i j = true := by
  rw [marked,Directory.sorted,List.mem_mergeSort,selected_mem,pair_fst hj,pair_snd hj,
    and_iff_right (pair_lt hi hj)]

def dir (p : Grid) (A : List Nat) : Mem :=
  let xs := p.marked A
  let pt := fun u => xs[u]?.getD 0
  append p.block (Plan.record xs)
    (append p.reserve
      (fun u => topKey A (pt u/p.Q*p.s.B) (pt u%p.Q*p.s.B))
      (fun u => p.s.top A (pt u/p.Q) (pt u%p.Q)))

def lookup (p : Grid) (m : Mem) (i j : Nat) : Work (Option Best) :=
  let q := Directory.find (Plan.ids m) (pair p.Q i j) p.depth
  let a := view m p.block
  ⟨q.val.map (fun u => ⟨(a u).toNat,(view a p.reserve u).toNat⟩),q.time+48⟩

theorem lookup_time {p : Grid} (h : p.Funded) (m : Mem) (i j : Nat) :
    (p.lookup m i j).time ≤ 20*p.s.B+60 := by
  have ht := find_time (Plan.ids m) (pair p.Q i j) p.depth
  have := h.speed
  dsimp only [lookup]; omega

theorem lookup_spec {p : Grid} {A : List Nat} {m : Mem} {i j : Nat}
    (h : p.Funded) (hn : A.length < p.reserve) (hm : Agrees p.dirSpace m (p.dir A))
    (hi : i < p.Q) (hj : j < p.Q) :
    match (p.lookup m i j).val with
    | none => p.flag A i j = false
    | some b => Opt A (i*p.s.B) (j*p.s.B) b := by
  have hw := marked_bound h hn
  have hz : (p.marked A).length < 2^p.depth := Nat.lt_of_le_of_lt hw
    (Nat.lt_log2_self)
  have hs : (p.marked A).Pairwise (· ≤ ·) := sorted_spec _
  have hf := find_spec (l := pair p.Q i j) hs hz
  simp only [dirSpace,dir] at hm
  simp only [lookup,Plan.ids_eq (left_part hm) hw]
  cases he : (Directory.find (p.marked A) (pair p.Q i j) p.depth).val with
  | none =>
    have e := hf.1.mp he
    simpa [marked_mem hi hj] using e
  | some u =>
    have hl := hf.2 _ he
    have hu := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hl).choose hw
    have hx := left_part (right_part hm) u hu
    have hy := right_part (right_part hm) u hu
    simp only [Option.map_some,hx,hy,hl,Option.getD_some,pair_fst hj,pair_snd hj,
      Int.toNat_natCast]
    exact ⟨Nat.le_refl _,rfl⟩

end Grid

end RangeMode.Cross
