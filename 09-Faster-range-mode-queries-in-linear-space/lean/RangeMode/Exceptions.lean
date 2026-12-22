module

public import RangeMode.Family

@[expose] public section

namespace RangeMode.Shape
open Bucket Thin Directory

/-- The exception directory has one dense row per right endpoint.
    A row stores two lengths-exlen arrays, sorted left positions
    (with sentinel N) and corresponding heavy maximizers. -/
def marks (z : Shape) (P : Prefixes) (r : Nat) :=
  sorted (badRow P z.N z.W z.d z.L r)

theorem marks_len (z : Shape) (P : Prefixes) (r : Nat) : (z.marks P r).length = z.exlen := by
  simp [marks, sorted, badRow_size, exlen]

def atMark (z : Shape) (P : Prefixes) (r i : Nat) :=
  ((z.marks P r)[i]?).getD z.N

def exWidth (z : Shape) := z.exlen + z.exlen
def exWords (z : Shape) := z.N * z.exWidth

def exceptions (z : Shape) (P : Prefixes) : Mem :=
  pack z.exWidth fun r =>
    append z.exlen (fun i => z.atMark P r i)
      (fun i => champion (score P (z.atMark P r i) r) z.d)

/-- Logical array view. An indexed read is a load, not a copy of the row. -/
def markView (z : Shape) (mem : Mem) : List Nat :=
  List.ofFn (fun i : Fin z.exlen => (mem i.val).toNat)

def exception (z : Shape) (mem : Mem) (l r : Nat) : Work (Option Nat) :=
  let row := view mem (r*z.exWidth)
  let i := Directory.find (z.markView row) l z.exbits
  ⟨i.val.map (fun a => (row (z.exlen+a)).toNat), i.time+16⟩

theorem exception_time (z : Shape) (mem : Mem) (l r : Nat) :
    (z.exception mem l r).time ≤ z.exbits * 20 + 28 := by
  have ht := find_time (z.markView (view mem (r*z.exWidth))) l z.exbits
  dsimp only [exception]
  omega

theorem exception_ok {z : Shape} {P : Prefixes} {r : Nat} {mem : Mem}
    (hm : Agrees z.exWords mem (z.exceptions P)) (hr : r < z.N) (l : Nat) :
    match (z.exception mem l r).val with
    | some i => i < z.d ∧ ∀ j < z.d, score P l r j ≤ score P l r i
    | none => l ∉ badRow P z.N z.W z.d z.L r := by
  have hrow := pack_at hm hr
  have ha := left_part hrow
  have hb := right_part hrow
  let row := view mem (r*z.exWidth)
  have hrw : z.markView row = z.marks P r := by
    apply List.ext_getElem
    · rw [markView,List.length_ofFn,marks_len]
    intro i hi hi'
    have hidx : i < z.exlen := by rwa [marks_len] at hi'
    simp only [markView, List.getElem_ofFn]
    have hu : row i = (z.atMark P r i : Nat) := ha i hidx
    simp only [hu, atMark, List.getElem?_eq_getElem hi', Option.getD_some, Int.toNat_natCast]
  have hn : (z.marks P r).length < 2^z.exbits := by
    rw [marks_len]
    exact Nat.lt_log2_self
  have hs : (z.marks P r).Pairwise (· ≤ ·) := sorted_spec _
  have hf := find_spec (l := l) hs hn
  dsimp only [row] at hrw
  simp only [exception, hrw]
  cases h : (Directory.find (z.marks P r) l z.exbits).val with
  | none =>
    have hn := hf.1.mp h
    simpa [marks,sorted] using hn
  | some i =>
    have hv := hf.2 i h
    have hi : i < z.exlen := by
      have hlt := (List.getElem?_eq_some_iff.mp hv).choose
      rwa [marks_len] at hlt
    have hw : z.atMark P r i = l := by simp [atMark,hv]
    have hx : row (z.exlen+i) = (champion (score P (z.atMark P r i) r) z.d : Nat) :=
      hb i hi
    rw [hw] at hx
    dsimp only [row] at hx
    simp only [Option.map_some, hx, Int.toNat_natCast]
    exact champion_spec (d := z.d) (Nat.pow_pos (by decide)) (score P l r)

end RangeMode.Shape
