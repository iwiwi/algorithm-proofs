module

public import RangeMode.CrossChunk

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

theorem same_champion {f g : Vec} {n : Nat} (h : ∀ i < n, f i = g i) :
    Directory.champion f n = Directory.champion g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : Directory.champion g n < n+1 := by
      by_cases he : n = 0
      · simp [he,Directory.champion]
      · exact Nat.lt_succ_of_lt (Directory.champion_spec (by omega) g).1
    rw [Directory.champion,Directory.champion,ih (fun i hi => h i (by omega))]
    dsimp only
    rw [h _ hp,h n (Nat.lt_succ_self _)]

namespace Spec

def base (s : Spec) := 2*s.R*s.R
def page (s : Spec) := s.base^s.w
def shortId (s : Spec) (a : Tag) := pair s.R (pair s.R (bit a.hot) a.id) a.value
def bundle (s : Spec) (z : Nat) (x : Strip) :=
  encode s.base s.w (fun i => s.shortId (s.tag z (x i)))
def decode (s : Spec) (pack i : Nat) : Tag :=
  let v := lane s.base pack i
  ⟨v/s.R%s.R,v%s.R,decide (v/s.R/s.R = 1)⟩

theorem short_lt (s : Spec) (z : Nat) (x : Point) : s.shortId (s.tag z x) < s.base :=
  pair_lt (pair_lt (Nat.lt_succ_of_le (bit_le x.hot)) (s.code_lt _ _)) (s.code_lt _ _)

theorem bundle_lt (s : Spec) (z : Nat) (x : Strip) : s.bundle z x < s.page :=
  encode_lt fun _ _ => s.short_lt _ _

theorem decoded {s : Spec} {i : Nat} (hi : i < s.w) (z : Nat) (x : Strip) :
    s.decode (s.bundle z x) i = s.tag z (x i) := by
  have hv : lane s.base (s.bundle z x) i = s.shortId (s.tag z (x i)) :=
    read_lane (fun k _ => s.short_lt z (x k)) hi
  simp only [decode,hv,shortId,tag,pair_fst (s.code_lt z _),pair_snd (s.code_lt z _)]
  cases (x i).hot <;> rfl

def tabSize (s : Spec) := s.R*(s.page*(s.page*2))
def tab (s : Spec) (z : Nat) : Mem :=
  pack (s.page*(s.page*2)) fun h =>
    pack (s.page*2) fun x => pack 2 fun y u =>
      let o := s.offer z h (s.decode x) (s.decode y)
      if u = 0 then o.1 else o.2

def peek (s : Spec) (mem : Mem) (h x y : Nat) :=
  let a := view mem (h*(s.page*(s.page*2)))
  let b := view (view a (x*(s.page*2))) (y*2)
  ((b 0).toNat,(b 1).toNat)

theorem peek_ok {s : Spec} {z : Nat} {mem : Mem}
    (hm : Agrees s.tabSize mem (s.tab z)) (t : Nat) (x y : Strip) :
    s.peek mem (s.code z t) (s.bundle z x) (s.bundle z y) = s.bid z t x y := by
  let h := s.code z t
  let a := s.bundle z x
  let b := s.bundle z y
  have ha := pack_at (pack_at (pack_at hm (s.code_lt z t)) (s.bundle_lt z x)) (s.bundle_lt z y)
  have he : s.peek mem h a b = s.offer z h (s.decode a) (s.decode b) := by
    simp only [peek,h,a,b,ha 0 (by decide),ha 1 (by decide),ite_true,
      ite_eq_right (by decide : ¬(1:Nat) = 0),Int.toNat_natCast]
  rw [he]
  let f := fun i => s.predict z h (s.decode a (i/s.w)) (s.decode b (i%s.w))
  let g := fun i => s.guess z t (x (i/s.w)) (y (i%s.w))
  have hh (i : Nat) (hi : i < s.w*s.w) : f i = g i := by
    dsimp only [f,a,b]
    rw [decoded ((Nat.div_lt_iff_lt_mul s.hw).mpr hi),decoded (Nat.mod_lt _ s.hw)]; rfl
  change (Directory.champion f (s.w*s.w),f (Directory.champion f (s.w*s.w))) =
    (Directory.champion g (s.w*s.w),g (Directory.champion g (s.w*s.w)))
  rw [same_champion hh,hh _ (Directory.champion_spec (Nat.mul_pos s.hw s.hw) g).1]

end Spec

end RangeMode.Cross
