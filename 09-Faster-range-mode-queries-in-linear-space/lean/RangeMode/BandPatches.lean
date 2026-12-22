module

public import RangeMode.BandScans

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

open Thinner (better better_ok)

def fixed (z : Strip q) := q.s.words+(z.space+(z.grid.patchSize+z.grid.patchSize))
def filters (z : Strip q) (P : Prefixes) :=
  append q.s.words (q.s.write P) (append z.space (z.both P)
    (append z.grid.patchSize (z.grid.prepare P false) (z.grid.prepare P true)))

def evaluate (z : Strip q) (P : Prefixes) (a : Mem) (left : Bool) (i j : Nat) :=
  let g := q.a.b.anchor i
  let h := q.a.b.anchor j
  let m := view a q.s.words
  let x := view m z.space
  let y := view x z.grid.patchSize
  let f := score P i j
  let u := fun c => q.s.query P a c i j
  Work.charge 256 (better f (z.run m f left i j)
    (better f (u (z.grid.locate x g h)) (u (z.grid.locate y h g))))

theorem evaluate_ok {A : List Nat} {i j : Nat} {a : Mem}
    (hp : q.a.b.Monotone (q.P A)) (hij : i ≤ j) (hj : j < q.Q)
    (hl : z.grid.lost (q.P A) (q.a.b.anchor i) (q.a.b.anchor j) = false)
    (ha : Agrees z.fixed a (z.filters (q.P A))) (left : Bool) :
    let P := q.P A
    let v := z.evaluate P a left i j
    v.time ≤ 682000000000*q.B ∧
      ∀ k < z.D, z.select P (block left i j/z.p.u) k → q.a.b.good P i j k →
        q.a.free P (q.a.b.anchor i) k →
        (q.a.graph P).edge (q.a.b.anchor i) (q.a.b.anchor j) k →
        score P i j k ≤ score P i j v.val := by
  let P := q.P A
  let g := q.a.b.anchor i
  let h := q.a.b.anchor j
  let m := view a q.s.words
  let x := view m z.space
  let y := view x z.grid.patchSize
  let f := score P i j
  let u := fun c => q.s.query P a c i j
  have hi := Nat.lt_of_le_of_lt hij hj
  have hg : g < z.grid.G := Frame.anchor_lt hi
  have hh : h < z.grid.G := Frame.anchor_lt hj
  have he : g ≤ h := Nat.div_le_div_right hij
  have hx := Twin.Grid.locate_ok hg hh (Twin.Grid.phase_spec he hl false).1
    (left_part (right_part (right_part ha)))
  have hy := Twin.Grid.locate_ok hh hg (Twin.Grid.phase_spec he hl true).1
    (right_part (right_part (right_part ha)))
  have hu := Ref.Core.thin (Twin.Grid.free hl)
  obtain ⟨t₁,h₁⟩ := run_ok hp hij hj hl (left_part (right_part ha)) f left
  obtain ⟨t₃,h₃⟩ := Screen.query_ok hp hi hj hu (z.grid.patch_small P false g h) (left_part ha) hx
  obtain ⟨t₄,h₄⟩ := Screen.query_ok hp hi hj hu (z.grid.patch_small P true h g) (left_part ha) hy
  let R := better f (u (z.grid.locate x g h)) (u (z.grid.locate y h g))
  have hR := better_ok f (u (z.grid.locate x g h)) (u (z.grid.locate y h g))
  have hF := better_ok f (z.run m f left i j) R
  constructor
  · have ht := q.bp
    change (z.run m f left i j).time ≤ _ at t₁
    change (u (z.grid.locate x g h)).time ≤ 1700000*q.B at t₃
    change (u (z.grid.locate y h g)).time ≤ 1700000*q.B at t₄
    change 256+(2048+(z.run m f left i j).time+
      (2048+(u (z.grid.locate x g h)).time+(u (z.grid.locate y h g)).time)) ≤ _
    omega
  · intro k hk hs ht hf hu
    have hd := Nat.lt_of_lt_of_le hk z.zone
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    rcases Twin.Grid.cover (p := z.grid) hp hk ha hb hu hf with hr|hr|⟨hr,hm⟩
    · exact Nat.le_trans (h₃ _ hd hr hf hu) (Nat.le_trans hR.1 hF.2)
    · exact Nat.le_trans (h₄ _ hd hr hf hu) (Nat.le_trans hR.2 hF.2)
    · exact Nat.le_trans (h₁ _ hs hr hm hf hu) hF.1

end Strip

end RangeMode.Band
