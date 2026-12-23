module
public import Two.Frontier.HighBound

@[expose] public section
namespace Two

/-- A single uniform bound at all spatial heights. -/
def group (H _j n : Nat) := amp H 23 2 n
def layer (j : Nat) (b : Bool) := if b then j+1 else j

variable {H i j l r n m : Nat}

theorem group_grow (H j : Nat) (e : n ≤ m) : group H j n ≤ group H j m :=
  amp_mono _ _ _ e
theorem group_sum (H j : Nat) (e : l+r ≤ n) :
    group H j l + group H j r ≤ group H j n := amp_sum H _ _ e
theorem group_mul (H j i n : Nat) : group H j (i*n) = i*group H j n :=
  (amp_scale ..).symm
theorem group_add (H j n m : Nat) :
    group H j (n+m) = group H j n+group H j m := amp_add ..

theorem Large.holds {d : Nat} (p : Large H) (j n : Nat) (e : i ≤ 23) (v : d ≤ 2) :
    amp H i d n ≤ group H j n :=
  p.raise e v _

theorem Large.groupMin (p : Large H) (j n : Nat) : n ≤ group H j n :=
  p.minAmp ..

theorem Large.groupStep (_p : Large H) (b : Bool) (j n : Nat) :
    group H j n ≤ group H (layer j b) n := Nat.le_refl _

theorem group_zero (H j : Nat) : group H j 0 = 0 := Nat.mul_zero _

namespace Station

open Keys Duo Lamp

variable {P : Int} {b : Bool} {s : Station} {a c u R : Nat}

theorem anchorBound (P : Int) (s : Station) :
    s.anchor P ≤ s.active.size := transmit_size ..

theorem crossingBound (P : Int) (s : Station) :
    s.crossing P ≤ s.raw.total+s.active.size := credit_bound ..

def Free (H j n : Nat) (x : Site) :=
  x.shadow.size ≤ amp H 7 0 (group H j n)+21

theorem free (p : Large H) (g : s.raw.total ≤ amp H 6 0 (group H j n)+20)
    (a₀ : s.active.size ≤ group H j n+1) : Free H j n s.site := by
  unfold Free Site.shadow
  split
  · have u : s.site.base.backstop.size ≤ s.raw.total+s.active.size := backstop_bound _
    have := p.minAmp 6 0 (group H j n)
    have := p.boost 6 0 (group H j n)
    simp only [Nat.reduceAdd] at *
    omega
  exact Nat.zero_le _

theorem Free.raise {x : Site} (h : Free H j n x) (p : Large H) (b : Bool) :
    Free H (layer j b) n x :=
  Nat.le_trans h (Nat.add_le_add_right (amp_mono _ _ _ (p.groupStep b j n)) _)

theorem Free.prev {x : Site} (f : Free H j i x) (e : i ≤ n) :
    x.shadow.size ≤ amp H 8 0 (group H j n)+21 := by
  have u := amp_mono H 7 0 (group_grow H j e)
  have v := amp_succ H 7 0 (group H j n)
  simp only [Nat.reduceAdd] at v
  unfold Free at f
  omega

theorem Free.back {x : Site} (f : Free H j i x) (e : i ≤ H*n) :
    x.shadow.size ≤ amp H 8 1 (group H j n)+21 := by
  have h := group_grow H j e
  rw [group_mul] at h
  have v := amp_mono H 7 0 h
  rw [←amp_scale] at v
  have v := Nat.le_trans v (amp_hm (Nat.le_refl H) 7 0 _)
  exact Nat.le_trans f (Nat.add_le_add_right v _)

end Station
end Two
