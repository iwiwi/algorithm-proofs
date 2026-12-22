module

public import RangeMode.SweepPhase

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Sort a score difference downward by sorting its negative upward.
A threshold on the rank is rounded to a union of whole buckets. -/
def bucket (d B : Nat) (f : Nat → Int) (k : Nat) := Dense.rank d f k / B
def mark (d B : Nat) (f : Nat → Int) (u : Int) (k : Nat) :=
  if f k < u then bucket d B f k else 0
def threshold (d B : Nat) (f : Nat → Int) (u : Int) :=
  let y := mark d B f u
  y (Directory.champion y d)

theorem threshold_lt {d B H : Nat} {f : Nat → Int} {u : Int}
    (hd : 0 < d) (hb : 0 < B) (hw : d = H*B) : threshold d B f u < H := by
  let y := mark d B f u
  have hx := (Directory.champion_spec hd y).1
  have hr : bucket d B f (Directory.champion y d) < H :=
    (Nat.div_lt_iff_lt_mul hb).mpr (hw ▸ (Dense.rank_eq hx f).1)
  change (if _ then _ else _) < _
  split
  · exact hr
  · omega

theorem pass {k d B : Nat} {f : Nat → Int} {u : Int} (hk : k < d) (h : f k < u) :
    bucket d B f k ≤ threshold d B f u := by
  have hh := (Directory.champion_spec (Nat.zero_lt_of_lt hk) (mark d B f u)).2 k hk
  change mark d B f u k ≤ threshold d B f u at hh
  rwa [mark,ite_eq_left h] at hh

theorem rounded {k d B : Nat} {f : Nat → Int} {u : Int} (hk : k < d)
    (h : bucket d B f k < threshold d B f u) : f k < u := by
  let y := mark d B f u
  let a := Directory.champion y d
  have ha : a < d := (Directory.champion_spec (Nat.zero_lt_of_lt hk) y).1
  change bucket d B f k < mark d B f u a at h
  rw [mark] at h
  split at h
  · rename_i he
    have hr : Dense.rank d f k < Dense.rank d f a := by
      apply Nat.lt_of_not_ge; intro hu
      exact Nat.not_le_of_gt h (Nat.div_le_div_right hu)
    exact Int.lt_of_le_of_lt (Dense.rank_mono hk ha hr) he
  · omega

theorem bucket_weight {B : Nat} (hb : 0 < B) (d : Nat) (f : Nat → Int) (i : Nat) :
    weight d (fun k => decide (bucket d B f k = i)) ≤ B := by
  apply Mix.injective_count (key := fun k => Dense.rank d f k % B)
  · exact fun _ _ => Nat.mod_lt _ hb
  intro a ha b hbb hx hy hr
  have hh : Dense.rank d f a / B = Dense.rank d f b / B :=
    (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm
  have he := Nat.div_add_mod (Dense.rank d f a) B
  rw [hh,hr,Nat.div_add_mod] at he
  have hx := (Dense.rank_eq ha f).2
  rw [← he,(Dense.rank_eq hbb f).2] at hx
  exact hx.symm

theorem detect {m : Nat} {f : Mask} {i : Nat} (hi : i < m) (h : f i = true) :
    1 ≤ weight m f := by
  rw [weight,← Mix.indicator hi]
  apply count_le
  intro j _ hj
  rwa [← of_decide_eq_true hj]

theorem union_le {d s : Nat} {S T : Mask} (U : Nat → Mask)
    (h : ∀ k < d, S k → T k ∨ ∃ i < s, U i k)
    {B : Nat} (hb : ∀ i < s, weight d (U i) ≤ B) : weight d S ≤ weight d T + s*B := by
  apply Nat.le_trans _ (Nat.add_le_add (Nat.le_refl _) (total_bound hb))
  unfold weight
  rw [total_flip s d,← total_add]
  apply total_le; intro k hk
  cases he : S k
  · exact Nat.zero_le _
  rcases h k hk he with ht|⟨i,hi,hu⟩
  · rw [ht]; exact Nat.le_add_right _ _
  · exact Nat.le_trans (detect (f := fun i => U i k) hi hu) (Nat.le_add_left _ _)

end RangeMode.Sweep
