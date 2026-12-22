module

public import RangeMode.RunForest

@[expose] public section

namespace RangeMode.Run
open Probe

theorem floor_split (x y c : Nat) {m : Nat} (hm : 0 < m) :
    ((x : Int) + y - c) / m =
    ((↑(x%m) + ↑(y%m) - (c : Int)) / m) + ↑(x/m) + ↑(y/m) := by
  have hn : (m : Int) ≠ 0 := by omega
  have he : (x : Int) + y - c = ↑(x%m) + ↑(y%m) - (c : Int) +
      ↑(x/m)*(m : Int) + ↑(y/m)*(m : Int) := by
    have h1 := congrArg (Int.ofNat) (Nat.div_add_mod' x m)
    have h2 := congrArg (Int.ofNat) (Nat.div_add_mod' y m)
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at h1 h2
    omega
  rw [he,Int.add_mul_ediv_right _ _ hn,Int.add_mul_ediv_right _ _ hn]

theorem residue_eq (x y c m : Nat) :
    (x%m+y%m)%m = c%m ↔ (m : Int) ∣ (x : Int)+y-c := by
  rw [← Nat.add_mod,← Int.natCast_inj,
    Int.natCast_emod,Int.natCast_emod,Int.natCast_add,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.dvd_iff_emod_eq_zero]

/-- A record for a nonzero multiple d has exactly the color s-d.
At a constant leaf the sum s includes both unshifted corner values. -/
def recordFor (g : Interval) (m : Nat) (d : Int) :=
  g.lo ≤ d ∧ d ≤ g.hi ∧ d ≠ 0 ∧ (m : Int) ∣ d

theorem record_unique {s c : Nat} {d e : Int} (hd : (s : Int)-d = c) (he : (s : Int)-e = c) :
    d = e := by omega

theorem hit_color {g : Interval} {m x y c : Nat}
    (hl : g.lo ≤ (x : Int)+y-c) (hu : (x : Int)+y-c ≤ g.hi) :
    (∃ d, recordFor g m d ∧ (↑(x+y : Nat) : Int)-d = c) ↔
      (x%m+y%m)%m = c%m ∧ x+y ≠ c := by
  rw [residue_eq]
  constructor
  · rintro ⟨d,⟨_,_,hn,hm⟩,hd⟩
    exact ⟨by rw [show (x : Int)+y-c = d by omega]; exact hm,by omega⟩
  · rintro ⟨hm,hn⟩
    exact ⟨(x : Int)+y-c,⟨hl,hu,by omega,hm⟩,by omega⟩

def modEntry (m x y c : Nat) (b : Bool) :=
  bit (b && decide ((x%m+y%m)%m = c%m))

def exactEntry (x y c : Nat) (b : Bool) :=
  bit (b && decide (x+y = c))

def subtractEntry (m x y c : Nat) (b : Bool) :=
  bit (b && decide ((x%m+y%m)%m = c%m ∧ x+y ≠ c))

theorem entry_eq (m x y c : Nat) (b : Bool) :
    modEntry m x y c b = exactEntry x y c b + subtractEntry m x y c b := by
  by_cases he : x+y = c
  · subst c; simp [modEntry,exactEntry,subtractEntry,bit]
  · simp [modEntry,exactEntry,subtractEntry,he,bit]

theorem corrected (n m : Nat) (x y c : Nat → Nat) (b : Nat → Bool) :
    total n (fun i => modEntry m (x i) (y i) (c i) (b i)) -
    total n (fun i => subtractEntry m (x i) (y i) (c i) (b i)) =
    total n (fun i => exactEntry (x i) (y i) (c i) (b i)) := by
  simp only [entry_eq,total_add,Nat.add_sub_cancel]

theorem corrected2 (n q m : Nat) (x y c : Nat → Nat → Nat) (b : Nat → Nat → Bool) :
    total n (fun i => total q (fun j => modEntry m (x i j) (y i j) (c i j) (b i j))) -
    total n (fun i => total q (fun j => subtractEntry m (x i j) (y i j) (c i j) (b i j))) =
    total n (fun i => total q (fun j => exactEntry (x i j) (y i j) (c i j) (b i j))) := by
  simp only [entry_eq,total_add,Nat.add_sub_cancel]

end RangeMode.Run
