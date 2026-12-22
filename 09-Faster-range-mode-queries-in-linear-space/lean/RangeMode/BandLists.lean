module

public import RangeMode.BandStrip

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

def encode (left : Bool) (P : Prefixes) (v : Nat) (a : Common) : Vec :=
  fun k => if k < a.s.U then
    if left then 2^a.a.b.p.l-1-a.a.b.quotient P v k else a.a.b.quotient P v k
    else 0

def choose (q : Common) (P : Prefixes) (rev : Bool) (v : Nat) (S : Mask) : Mask :=
  fun k => S k && (if rev then q.a.free P v k else true)

def target (z : Strip q) (P : Prefixes) (rev : Bool) (g h : Nat) :=
  let y := z.grid.z rev
  choose q P rev (y.right g h) (z.grid.mask P rev (y.left g h) (y.right g h))

def addr (z : Strip q) (P : Prefixes) (rev : Bool) (g h : Nat) :=
  let y := z.grid.z rev
  let u := y.left g h
  let v := y.right g h
  let l := z.grid.phase P rev u v
  pair z.G (pair z.grid.types l (y.code P l u v)) v

def cards (z : Strip q) (P : Prefixes) (left rev : Bool) (i : Nat) : Tint.Card :=
  let v := i%z.G
  let l := i/z.G/z.grid.types
  let c := i/z.G%z.grid.types
  ⟨choose q P rev v ((z.grid.z rev).lookup P l v c),encode left P v q⟩

theorem card_spec (hg : g < z.G) (hh : h < z.G) (he : g ≤ h)
    (hl : z.grid.lost P g h = false) (left rev : Bool) :
    let i := z.addr P rev g h
    i < z.largeCount ∧
    z.cards P left rev i =
      ⟨z.target P rev g h,encode left P ((z.grid.z rev).right g h) q⟩ := by
  let y := z.grid.z rev
  let l := z.grid.phase P rev (y.left g h) (y.right g h)
  have hv : y.right g h < z.G := by unfold Zone.right; split <;> assumption
  have hx : y.code P l (y.left g h) (y.right g h) < z.grid.types := y.code_lt ..
  refine ⟨pair_lt (pair_lt (Twin.Grid.phase_spec he hl rev).1 hx) hv,?_⟩
  dsimp only [cards,addr]
  simp only [l,y] at hv hx
  rw [pair_snd hv,pair_fst hv,pair_snd hx,pair_fst hx]
  rfl

theorem inside {rev : Bool} (he : z.target P rev g h k) : k < q.s.U :=
  Nat.lt_of_lt_of_le (Twin.Grid.limit (p := z.grid) (Bool.and_eq_true_iff.mp he).1) z.zone

theorem many (he : g ≤ h) (hl : z.grid.lost P g h = false) (rev : Bool) :
    z.kit.many (z.target P rev g h) := by
  change weight z.bins.span (z.target P rev g h) ≤ 72*(2^z.d*(z.bins.B*z.bins.t))
  rw [trim (S := z.target P rev g h) (D := z.bins.span) z.grid.sp
    (fun _ hk => inside hk),z.eqB',z.eqt]
  apply Nat.le_trans _ (Nat.le_trans (Zone.list_size (Twin.Grid.phase_spec he hl rev).2) _)
  · apply count_le; intro k _ hk
    exact (Bool.and_eq_true_iff.mp hk).1
  · change 9*q.s.w*z.bucket ≤ _
    rw [Nat.mul_assoc,z.step,← Nat.mul_assoc]; exact Nat.le_refl _

theorem raw_bound (hp : q.a.b.Monotone P) (hk : k < q.s.U) (v : Nat) :
    q.a.b.quotient P v k < 2^q.a.b.p.l :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hp.bound k hk _)

theorem bound (hp : q.a.b.Monotone P) (left : Bool) (v : Nat) :
    Deep.Bounded z.kit.span q.a.b.p.l (encode left P v q) := by
  intro k _
  have ht : 0 < 2^q.a.b.p.l := Nat.pow_pos (by decide)
  rw [encode]
  split
  · rename_i hk
    have h₂ := raw_bound hp hk v
    split <;> omega
  · exact ht

end Strip

end RangeMode.Band
