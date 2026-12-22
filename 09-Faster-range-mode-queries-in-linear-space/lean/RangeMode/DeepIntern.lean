module

public import RangeMode.DeepMini
public import RangeMode.PackedWord

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- All vectors in a book are considered on their first t coordinates. -/
abbrev Book := Nat → Vec

def same (t : Nat) (x y : Vec) := decide (∀ i : Fin t, x i = y i)
def name (G t : Nat) (Y : Book) (x : Vec) :=
  Directory.champion (fun j => bit (same t (Y j) x)) G

theorem name_lt {G : Nat} (hp : 0 < G) (t : Nat) (Y : Book) (x : Vec) :
    name G t Y x < G := (Directory.champion_spec hp _).1

theorem same_iff {x y : Vec} {t : Nat} : same t x y ↔ ∀ i < t, x i = y i := by
  simp only [same,decide_eq_true_eq]
  exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.isLt⟩

theorem name_congr {x y : Vec} {t : Nat} (h : ∀ i < t, x i = y i) (G : Nat) (Y : Book) :
    name G t Y x = name G t Y y := by
  have he : (fun j => bit (same t (Y j) x)) = (fun j => bit (same t (Y j) y)) := by
    funext j; unfold same
    simp only [fun i : Fin t => h i i.isLt]
  rw [name,name,he]

theorem name_spec {G j : Nat} (hj : j < G) (t : Nat) (Y : Book) :
    ∀ i < t, Y (name G t Y (Y j)) i = Y j i := by
  have hv := (Directory.champion_spec (Nat.zero_lt_of_lt hj)
    (fun k => bit (same t (Y k) (Y j)))).2 j hj
  have he : same t (Y j) (Y j) = true := same_iff.mpr (fun _ _ => rfl)
  apply same_iff.mp
  change bit (same t (Y j) (Y j)) ≤ bit (same t (Y (name G t Y (Y j))) (Y j)) at hv
  cases e : same t (Y (name G t Y (Y j))) (Y j) with
  | true => rfl
  | false => rw [e,he] at hv; contradiction

def maskWord (t : Nat) (S : Mask) := encode 2 t (fun i => bit (S i))
def marked (s i : Nat) := decide (lane 2 s i = 1)

theorem maskWord_lt (t : Nat) (S : Mask) : maskWord t S < 2^t :=
  encode_lt fun i _ => Nat.lt_succ_of_le (bit_le (S i))

theorem maskWord_at {t i : Nat} (hi : i < t) (S : Mask) :
    marked (maskWord t S) i = S i := by
  have hb (j : Nat) (_ : j < t) : bit (S j) < 2 := Nat.lt_succ_of_le (bit_le _)
  rw [marked,maskWord,read_lane hb hi]
  cases S i <;> rfl

theorem maskWord_congr {t : Nat} {S T : Mask} (h : ∀ i < t, S i = T i) :
    maskWord t S = maskWord t T := encode_eq fun i hi => congrArg bit (h i hi)

/-- f may have repeated IDs. We tag every slot, even an unused slot. -/
def dictSize (w : Nat) := 1+2^w*2

def slot (b w r : Nat) (f : Vec) (a : Nat) :=
  Directory.champion (fun j => bit (decide (localHash b w (magic b w r f) (f j) = a))) r

def dict (b w r : Nat) (f data : Vec) : Mem :=
  append 1 (fun _ => magic b w r f)
    (pack 2 (fun a l =>
      let id := f (slot b w r f a)
      if l = 0 then id else data id))

def accessDict (b w : Nat) (mem : Mem) (key : Nat) : Option Nat :=
  let a := localHash b w (mem 0).toNat key
  let p := view (view mem 1) (a*2)
  if (p 0).toNat = key then some (p 1).toNat else none

theorem access_spec {b w r : Nat} {f data : Vec} {mem : Mem}
    (hm : Agrees (dictSize w) mem (dict b w r f data)) (h : w ≤ b)
    (hu : Bounded r b f) (hs : 6*(r*r) < 2^w) (key : Nat) :
    match accessDict b w mem key with
    | some x => x = data key
    | none => ∀ j < r, f j ≠ key := by
  let a := localHash b w (magic b w r f) key
  let k := slot b w r f a
  have hx := left_part hm 0 (by decide)
  have hd := pack_at (right_part hm) (local_bound h (magic b w r f) key)
  have he : ((view (view mem 1) (a*2)) 0).toNat = f k := by
    rw [show view (view mem 1) (a*2) 0 = (f k : Int) from hd 0 (by decide)]
    rfl
  have hv : ((view (view mem 1) (a*2)) 1).toNat = data (f k) := by
    rw [show view (view mem 1) (a*2) 1 = (data (f k) : Int) from hd 1 (by decide)]
    rfl
  simp only [accessDict,hx,Int.toNat_natCast]
  change (match (if (view (view mem 1) (a*2) 0).toNat = key then
    some (view (view mem 1) (a*2) 1).toNat else none) with
    | some x => x = data key
    | none => ∀ j < r, f j ≠ key)
  rw [he,hv]
  by_cases hne : f k = key
  · rw [ite_eq_left hne,hne]
  · rw [ite_eq_right hne]
    intro j hj hj'
    let g := fun i => bit (decide (localHash b w (magic b w r f) (f i) = a))
    obtain ⟨hk,ho⟩ := Directory.champion_spec (Nat.zero_lt_of_lt hj) g
    have hh : g j ≤ g k := ho _ hj
    have hg : localHash b w (magic b w r f) (f j) = a := by rw [hj']
    have hu' : localHash b w (magic b w r f) (f k) = a := by
      apply Classical.byContradiction; intro ht
      simp [g,hg,ht,bit] at hh
    exact hne ((perfect_small h hu hs hk hj (hu'.trans hg.symm)).trans hj')

end RangeMode.Deep
