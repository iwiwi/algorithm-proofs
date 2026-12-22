module

public import RangeMode.DeepHash

@[expose] public section

/-! Fixed seeds, chosen over all coordinates of an endpoint pair.
The same finite averaging argument builds one-probe dictionaries. -/
namespace RangeMode.Deep
open Probe Packed

def agreeErr (b w : Nat) (X Y : Vec) (z k : Nat) :=
  decide (X k ≠ Y k ∧ hash b w z (X k) = hash b w z (Y k))

def errors (b w d : Nat) (X Y : Vec) (z : Nat) :=
  total d (fun k => bit (agreeErr b w X Y z k))

def seed (b w d : Nat) (X Y : Vec) :=
  Directory.champion (fun z => d-errors b w d X Y z) (2^(2*b))

theorem seed_bound (b w d : Nat) (X Y : Vec) : seed b w d X Y < 2^(2*b) :=
  (Directory.champion_spec (Nat.pow_pos (by decide)) _).1

theorem seed_min {b z : Nat} (hz : z < 2^(2*b)) (w d : Nat) (X Y : Vec) :
    errors b w d X Y (seed b w d X Y) ≤ errors b w d X Y z := by
  have he : d-errors b w d X Y z ≤ d-errors b w d X Y (seed b w d X Y) :=
    (Directory.champion_spec (Nat.pow_pos (by decide)) (fun u => d-errors b w d X Y u)).2 z hz
  have hu (a : Nat) : errors b w d X Y a ≤ d := by
    simpa only [Nat.mul_one] using! total_bound (n := d) (fun k _ =>
      bit_le (agreeErr b w X Y a k))
  have := hu (seed b w d X Y)
  omega

def Bounded (d b : Nat) (X : Vec) := ∀ k < d, X k < 2^b

theorem seed_ok {b w d : Nat} {X Y : Vec} (h : w ≤ b)
    (hx : Bounded d b X) (hy : Bounded d b Y) :
    2^w * errors b w d X Y (seed b w d X Y) ≤ 6*d := by
  have hv : 2^(2*b)*errors b w d X Y (seed b w d X Y) ≤
      total (2^(2*b)) (errors b w d X Y) := by
    rw [← total_const]
    exact total_le fun _ hz => seed_min hz w d X Y
  have hu : total (2^(2*b)) (errors b w d X Y) ≤ d*(6*2^(2*b-w)) := by
    unfold errors
    rw [total_flip]
    apply total_bound
    intro k hk
    by_cases he : X k = Y k
    · simp [agreeErr,he,bit,total_const]
    · simpa only [agreeErr,he,ne_eq,not_false_eq_true,true_and] using
        collision h (hx k hk) (hy k hk) he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := 2*b-w))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (by omega : w ≤ 2*b)]
  exact Nat.le_trans (Nat.le_trans hv hu) (Nat.le_of_eq (by ac_rfl))

def rows (r : Nat) (f : Vec) : Vec := fun u => f (u/r)
def cols (r : Nat) (f : Vec) : Vec := fun u => f (u%r)
def color (b w r : Nat) (f : Vec) :=
  seed b w (r*r) (rows r f) (cols r f)

theorem perfect {b w r : Nat} {f : Vec} (h : w ≤ b)
    (hu : Bounded r b f) (hs : 6*(r*r) < 2^w)
    {i j : Nat} (hi : i < r) (hj : j < r)
    (he : hash b w (color b w r f) (f i) = hash b w (color b w r f) (f j)) :
    f i = f j := by
  have hr : 0 < r := Nat.zero_lt_of_lt hi
  have hv := seed_ok (X := rows r f) (Y := cols r f) (d := r*r) h
    (fun _ hk => hu _ ((Nat.div_lt_iff_lt_mul hr).mpr hk))
    (fun _ _ => hu _ (Nat.mod_lt _ hr))
  have hp : i*r+j < r*r := Digits.pair_lt hi hj
  by_cases hn : f i = f j
  · exact hn
  have hz : agreeErr b w (rows r f) (cols r f) (color b w r f) (i*r+j) := by
    simp only [agreeErr,rows,cols,decide_eq_true_eq,show i*r+j = Digits.pair r i j from rfl,
      Digits.pair_fst hj,Digits.pair_snd hj]
    exact ⟨hn,he⟩
  have hl : 1 ≤ errors b w (r*r) (rows r f) (cols r f) (color b w r f) :=
    Nat.le_trans (Nat.le_of_eq (bit_eq hz).symm) (one_term hp (fun i => bit (agreeErr b w (rows r f) (cols r f) (color b w r f) i)))
  have := Nat.le_trans (Nat.le_mul_of_pos_right (2^w) hl) hv
  omega

end RangeMode.Deep
