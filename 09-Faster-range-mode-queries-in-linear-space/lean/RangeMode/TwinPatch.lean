module

public import RangeMode.TwinDesk

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

def line (p : Grid) := p.G*p.s.listSize
def patchSize (p : Grid) := p.G*p.G+p.s.delay*p.line

def prepare (p : Grid) (P : Prefixes) (rev : Bool) :=
  append (p.G*p.G) (pack p.G fun u v => p.phase P rev u v)
    (pack p.line fun l => pack p.s.listSize fun u => p.s.codes ((p.z rev).patch P l u))

def locate (p : Grid) (a : Mem) (u v : Nat) :=
  let l := (view a (u*p.G) v).toNat
  view (view (view a (p.G*p.G)) (l*p.line)) (u*p.s.listSize)

theorem locate_ok {p : Grid} {P : Prefixes} {rev : Bool} {a : Mem} {u v : Nat}
    (hu : u < p.G) (hv : v < p.G) (hl : p.phase P rev u v < p.s.delay)
    (hm : Agrees p.patchSize a (p.prepare P rev)) :
    Agrees p.s.listSize (p.locate a u v) (p.s.codes (p.patch P rev u v)) := by
  rw [locate,pack_at (left_part hm) hu v hv,Int.toNat_natCast]
  exact pack_at (pack_at (right_part hm) hl) hu

def fixed (p : Grid) := p.s.words+(p.words+(p.patchSize+p.patchSize))
def filters (p : Grid) (P : Prefixes) :=
  append p.s.words (p.s.write P) (append p.words (p.write P)
    (append p.patchSize (p.prepare P false) (p.prepare P true)))

open Thinner (better better_ok)

def evaluate (p : Grid) (P : Prefixes) (a b : Mem) (i j : Nat) :=
  let g := p.a.b.anchor i
  let h := p.a.b.anchor j
  let m := view a p.s.words
  let x := view m p.words
  let y := view x p.patchSize
  let f := score P i j
  let runOne := fun c => p.s.query P a c i j
  Work.charge 256 (better f (p.query m f g h)
    (better f (runOne b)
      (better f (runOne (p.locate x g h)) (runOne (p.locate y h g)))))

theorem evaluate_ok {p : Grid} (hsize : p.balanced) {P : Prefixes} {i j : Nat} {S : Mask} {a b : Mem}
    (hp : p.a.b.Monotone P) (hij : i ≤ j) (hj : j < p.a.b.Q)
    (hl : p.lost P (p.a.b.anchor i) (p.a.b.anchor j) = false) (hs : p.s.Small S)
    (ha : Agrees p.fixed a (p.filters P)) (hb : Agrees p.s.listSize b (p.s.codes S)) :
    let v := p.evaluate P a b i j
    v.time ≤ 487000000*p.B ∧
      ∀ k < p.U, (S k ∨ k < p.D) → p.a.b.good P i j k →
        p.a.free P (p.a.b.anchor i) k →
        (p.a.graph P).edge (p.a.b.anchor i) (p.a.b.anchor j) k →
        score P i j k ≤ score P i j v.val := by
  let g := p.a.b.anchor i
  let h := p.a.b.anchor j
  let m := view a p.s.words
  let x := view m p.words
  let y := view x p.patchSize
  let f := score P i j
  let u := fun c => p.s.query P a c i j
  have hi := Nat.lt_of_le_of_lt hij hj
  have hg : g < p.G := Frame.anchor_lt hi
  have hh : h < p.G := Frame.anchor_lt hj
  have he : g ≤ h := Nat.div_le_div_right hij
  have hx := locate_ok hg hh (phase_spec he hl false).1 (left_part (right_part (right_part ha)))
  have hy := locate_ok hh hg (phase_spec he hl true).1 (right_part (right_part (right_part ha)))
  have hu := Ref.Core.thin (free hl)
  obtain ⟨t₁,h₁⟩ := query_ok hsize hp (left_part (right_part ha)) hg hh he hl f
  obtain ⟨t₂,h₂⟩ := Screen.query_ok hp hi hj hu hs (left_part ha) hb
  obtain ⟨t₃,h₃⟩ := Screen.query_ok hp hi hj hu (p.patch_small P false g h) (left_part ha) hx
  obtain ⟨t₄,h₄⟩ := Screen.query_ok hp hi hj hu (p.patch_small P true h g) (left_part ha) hy
  let R := better f (u (p.locate x g h)) (u (p.locate y h g))
  let L := better f (u b) R
  have hR := better_ok f (u (p.locate x g h)) (u (p.locate y h g))
  have hL := better_ok f (u b) R
  have hF := better_ok f (p.query m f g h) L
  constructor
  · have ht : 0 < p.B := p.s.bp
    change (p.query m f g h).time ≤ _ at t₁
    change (u b).time ≤ 1700000*p.B at t₂
    change (u (p.locate x g h)).time ≤ 1700000*p.B at t₃
    change (u (p.locate y h g)).time ≤ 1700000*p.B at t₄
    change 256+(2048+(p.query m f g h).time+(2048+(u b).time+
      (2048+(u (p.locate x g h)).time+(u (p.locate y h g)).time))) ≤ _
    omega
  · intro k hk hd ht hf hu
    rcases hd with hs|hd
    · exact Nat.le_trans (h₂ _ hk hs hf hu) (Nat.le_trans hL.1 hF.2)
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    rcases cover hp hd ha hb hu hf with hr|hr|⟨hr,hs⟩
    · exact Nat.le_trans (h₃ _ hk hr hf hu) (Nat.le_trans hR.1 (Nat.le_trans hL.2 hF.2))
    · exact Nat.le_trans (h₄ _ hk hr hf hu) (Nat.le_trans hR.2 (Nat.le_trans hL.2 hF.2))
    · exact Nat.le_trans (h₁ _ hd hr hs hf hu) hF.1

end Grid

end RangeMode.Twin
