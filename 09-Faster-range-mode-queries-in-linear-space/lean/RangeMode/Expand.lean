module

public import RangeMode.Maxima

@[expose] public section

/-! From an optimal span answer, extend the interval in either direction.
This interface is reusable for arbitrary aligned-query indexes. -/
namespace RangeMode.Fringe
open Positions

def front (a : Access) (n l u r : Nat) (old : Best) :=
  scan a.item (ahead a r) n l (u-l) old

def back (a : Access) (n l v r : Nat) (old : Best) :=
  scan a.item (behind a l) n v (r-v) old

theorem front_run {A : List Nat} {a : Access} (ha : Correct A a) {l u r : Nat}
    (hl : l ≤ u) (hu : u ≤ r) (hr : r ≤ A.length) (old : Best) :
    Run (freq A l r) (fun j => freq A j r (key A j)) l (u-l) old
      (front a A.length l u r old) := by
  apply scan_spec
  · intro j _ hj
    exact ahead_iff ha (by omega) hr
  · intro j hj hju
    rw [ha.item j (by omega)]
    have he := freq_add A (key A j) hj (show j ≤ r by omega)
    exact ⟨by omega,Nat.le_trans (slice_count_bound _ _ _) List.count_le_length⟩

theorem back_run {A : List Nat} {a : Access} (ha : Correct A a) {l v r : Nat}
    (hl : l ≤ v) (hv : v ≤ r) (hr : r ≤ A.length) (old : Best) :
    Run (freq A l r) (fun j => freq A l (j+1) (key A j)) v (r-v) old
      (back a A.length l v r old) := by
  apply scan_spec
  · intro j hj hjr
    exact behind_iff ha (by omega) (by omega)
  · intro j hj hjr
    rw [ha.item j (by omega)]
    have he := freq_add A (key A j) (show l ≤ j+1 by omega) (show j+1 ≤ r by omega)
    exact ⟨by omega,Nat.le_trans (slice_count_bound _ _ _) List.count_le_length⟩

theorem back_covers {A : List Nat} {a : Access} (ha : Correct A a) {l v r : Nat}
    (hl : l ≤ v) (hv : v ≤ r) (hr : r ≤ A.length) (old : Best) (x : Nat) (hx : 0 < freq A v r x) :
    freq A l r x ≤ (back a A.length l v r old).val.freq := by
  obtain ⟨j,hj,hjr,hk,he⟩ := last_hit hl hv hr hx
  have hh := (back_run ha hl hv hr old).dominates j hj (by omega)
  rwa [hk,he] at hh

def expand (a : Access) (n l u v r : Nat) (old : Best) : Work Best :=
  let f := front a n l u r old
  Work.charge (12 + f.time) (back a n l v r f.val)

theorem expand_spec {A : List Nat} {a : Access} (ha : Correct A a) {l u v r : Nat}
    (hl : l ≤ u) (hu : u ≤ v) (hv : v ≤ r) (hr : r ≤ A.length)
    {old : Best} (ho : Opt A u v old) :
    let out := expand a A.length l u v r old
    Opt A l r out.val ∧ out.time ≤ 20+148*((u-l)+(r-v)) := by
  let f := front a A.length l u r old
  let b := back a A.length l v r f.val
  have hf := front_run ha hl (Nat.le_trans hu hv) hr old
  have hb := back_run ha (Nat.le_trans hl hu) hv hr f.val
  have h1 : old.freq ≤ f.val.freq := hf.mono
  have h2 : f.val.freq ≤ b.val.freq := hb.mono
  have h3 : Fits (freq A l r) old := by
    have he := ho.fits
    unfold Fits at *
    rw [freq_add A old.key hl (by omega),freq_add A old.key hu hv]
    omega
  have hs : b.val.freq ≤ freq A l r b.val.key := hb.sound (hf.sound h3)
  have hc : b.val.freq = peak A l r := by
    apply Nat.le_antisymm (Nat.le_trans hs (upper _ _ _ _))
    let x := topKey A l r
    change freq A l r x ≤ b.val.freq
    by_cases hx : 0 < freq A l u x
    · obtain ⟨j,hj,hju,hk,he⟩ := first_hit hl (Nat.le_trans hu hv) hr hx
      have hc := hf.dominates j hj (by omega)
      rw [hk,he] at hc
      exact Nat.le_trans hc h2
    by_cases hy : 0 < freq A v r x
    · exact back_covers ha (Nat.le_trans hl hu) hv hr f.val x hy
    have ho' := ho.eq
    have hu' := upper A u v x
    rw [freq_add A x hl (by omega),freq_add A x hu hv]
    omega
  refine ⟨⟨hs,hc⟩,?_⟩
  have t1 : f.time + 64*old.freq ≤ 4 + 84*(u-l) + 64*f.val.freq := hf.time
  have t2 : b.time + 64*f.val.freq ≤ 4 + 84*(r-v) + 64*b.val.freq := hb.time
  have h4 := gain A hl hu hv hr
  have ho' := ho.eq
  change 12+f.time+b.time ≤ _
  omega

/-- If an optimal frequency f>0 is first reached in [v,r), scan
    that block with a provisional lower bound f-1 and recover a witness. -/
theorem recover {A : List Nat} {a : Access} (ha : Correct A a) {l v r : Nat}
    (hl : l ≤ v) (hv : v ≤ r) (hr : r ≤ A.length) {f : Nat}
    (hf : peak A l r = f) (hbefore : peak A l v < f) :
    let out := back a A.length l v r ⟨0,f-1⟩
    Opt A l r out.val ∧ out.time ≤ 68 + 84*(r-v) := by
  let x := topKey A l r
  have ht : freq A l r x = f := hf
  have hx : 0 < freq A v r x := by
    have he := freq_add A x hl hv
    have hu := upper A l v x
    omega
  let z : Best := ⟨0,f-1⟩
  let b := back a A.length l v r z
  have hc : freq A l r x ≤ b.val.freq := back_covers ha hl hv hr z x hx
  have hrn := back_run ha hl hv hr z
  have hs : Fits (freq A l r) b.val := by
    have hh : b.val = z ∨ Fits (freq A l r) b.val := hrn.fits
    rcases hh with he | h
    · rw [he] at hc
      change _ ≤ f-1 at hc
      omega
    · exact h
  have hu := Nat.le_trans hs (upper A l r b.val.key)
  have he : b.val.freq = peak A l r := by omega
  have tw : b.time + 64*(f-1) ≤ 4+84*(r-v)+64*b.val.freq := hrn.time
  exact ⟨⟨hs,he⟩,show b.time ≤ 68+84*(r-v) by omega⟩

end RangeMode.Fringe
