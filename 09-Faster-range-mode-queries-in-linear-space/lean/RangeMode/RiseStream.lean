module

public import RangeMode.RiseRank
public import RangeMode.PackedWord

@[expose] public section

namespace RangeMode.Rise
open Probe Packed Thin Digits Deep

/-- A dense stream of fixed-width records with random access. -/
def group (w b : Nat) (f : Vec) (j : Nat) :=
  encode b w fun k => f (pair w j k)

def stream (w b : Nat) (f : Vec) : Mem := fun j => group w b f j

def read (w b : Nat) (m : Mem) (i : Nat) :=
  lane b (m (i/w)).toNat (i%w)

def twin (w b x y s : Nat) := if s < w then lane b x s else lane b y (s-w)

theorem group_lt {b : Nat} {f : Vec} (hf : ∀ i, f i < b) (w j : Nat) :
    group w b f j < b^w := encode_lt (fun _ _ => hf _)

theorem group_at {b w i : Nat} {f : Vec} (hf : ∀ a, f a < b) (hi : i < w) (j : Nat) :
    lane b (group w b f j) i = f (pair w j i) :=
  read_lane (fun _ _ => hf _) hi

theorem stream_at {b w n i : Nat} {f : Vec} {m : Mem}
    (hf : ∀ a, f a < b) (hm : Agrees n m (stream w b f)) (hi : i < n*w) :
    read w b m i = f i := by
  have hw := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  rw [read,hm _ ((Nat.div_lt_iff_lt_mul hw).mpr hi),stream,Int.toNat_natCast,
    group_at hf (Nat.mod_lt _ hw),Rule.pair_eta]

theorem twin_at {b w n s i : Nat} {f : Vec} {m : Mem}
    (hf : ∀ a, f a < b) (hm : Agrees n m (stream w b f))
    (hs : s/w+1 < n) (hi : i < w) :
    twin w b (m (s/w)).toNat (m (s/w+1)).toNat (s%w+i) = f (s+i) := by
  have hu := Nat.mod_lt s (Nat.zero_lt_of_lt hi)
  have he := Nat.div_add_mod' s w
  rw [hm _ (by omega : s/w < n),hm _ hs,stream,stream,Int.toNat_natCast,Int.toNat_natCast]
  unfold twin
  split
  · rename_i hx
    rw [group_at hf hx, pair, ← Nat.add_assoc, he]
  · have hx : s%w+i-w < w := by omega
    rw [group_at hf hx,pair,Nat.succ_mul]
    exact congrArg f (by omega)

theorem initial {a n : Nat} (ha : a ≤ n) :
    total n (fun k => bit (decide (k < a))) = a := by
  induction n with
  | zero => rw [total]; omega
  | succ n ih =>
    rw [total]
    by_cases he : a ≤ n
    · rw [ih he]; simp [bit,Nat.not_lt_of_le he]
    · have hn : total n (fun k => bit (decide (k < a))) = total n (fun _ => 1) := by
        apply total_congr; intro i hi; exact bit_eq (decide_eq_true (by omega))
      rw [hn,total_const,bit_eq (decide_eq_true (by omega))]; omega

/-- Count the entries passing the comparison in the specified short window.
The sequential loop here runs only when building the common table. -/
def compareWindow (w b x y s u a : Nat) :=
  total u (fun i => bit (decide (twin w b x y (s+i) ≤ a)))

def entries (w b : Nat) := b^w*(b^w*(w*(w*b)))
def table (w b : Nat) : Mem :=
  pack (b^w*(w*(w*b))) fun x =>
    pack (w*(w*b)) fun y => pack (w*b) fun s => pack b fun u a => compareWindow w b x y s u a

def lookup (w b : Nat) (m : Mem) (x y s u a : Nat) :=
  (m (pair (b^w*(w*(w*b))) x (pair (w*(w*b)) y (pair (w*b) s (pair b u a))))).toNat

theorem lookup_eq {m : Mem} {w b x y s u a : Nat}
    (hm : Agrees (entries w b) m (table w b))
    (hx : x < b^w) (hy : y < b^w) (hs : s < w) (hu : u < w) (ha : a < b) :
    lookup w b m x y s u a = compareWindow w b x y s u a := by
  have h := pack_at (pack_at (pack_at (pack_at hm hx) hy) hs) hu _ ha
  exact Eq.trans (congrArg Int.toNat h) (Int.toNat_natCast _)

def runCount (w b : Nat) (t m : Mem) (s u a : Nat) :=
  lookup w b t (m (s/w)).toNat (m (s/w+1)).toNat (s%w) u a

theorem runCount_eq {w b n s u a : Nat} {t m : Mem} {f : Vec}
    (hf : ∀ i, f i < b) (ht : Agrees (entries w b) t (table w b))
    (hm : Agrees n m (stream w b f)) (hs : s/w+1 < n) (hu : u < w) (ha : a < b) :
    runCount w b t m s u a = total u (fun i => bit (decide (f (s+i) ≤ a))) := by
  have hb (j : Nat) (hj : j < n) : (m j).toNat < b^w := by
    rw [hm j hj,stream,Int.toNat_natCast]; exact group_lt hf _ _
  rw [runCount,lookup_eq ht (hb _ (by omega)) (hb _ hs)
    (Nat.mod_lt _ (Nat.zero_lt_of_lt hu)) hu ha]
  apply total_congr; intro i hi
  rw [twin_at hf hm hs (Nat.lt_trans hi hu)]

end RangeMode.Rise
