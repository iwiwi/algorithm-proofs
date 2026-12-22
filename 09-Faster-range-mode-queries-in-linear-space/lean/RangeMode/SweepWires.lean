module

public import RangeMode.SweepBudget

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

def seeds (s : Screen) := 2^(2*s.η)
def contexts (s : Screen) := s.a.b.p.G*s.rad*s.rad*s.seeds
def code (s : Screen) (g m v z : Nat) := pair s.seeds (pair s.rad (pair s.rad g m) v) z

def pane (s : Screen) (P : Prefixes) (i : Nat) (side : Bool) (q : Nat) :=
  let g := q/s.seeds/s.rad/s.rad
  let m := q/s.seeds/s.rad%s.rad
  let v := q/s.seeds%s.rad
  let z := q%s.seeds
  if side then s.right P i g m z else s.left P i g m v z

def length (s : Screen) (i : Nat) := s.n i*(s.shape i).size
def cache (s : Screen) (i : Nat) := s.contexts*s.length i
def rows (s : Screen) (P : Prefixes) (i : Nat) (side : Bool) :=
  pack (s.length i) fun q => (s.stage i).answers (s.pane P i side q)
def space (s : Screen) (i : Nat) := (s.stage i).cells+(s.cache i+s.cache i)
def block (s : Screen) (P : Prefixes) (i : Nat) :=
  append (s.stage i).cells (s.stage i).table
    (append (s.cache i) (s.rows P i false) (s.rows P i true))

def addr (s : Screen) (i : Nat) (mem : Mem) (side : Bool) (g m v z : Nat) : Mem :=
  let x := view mem (s.stage i).cells
  let f := if side then view x (s.cache i) else x
  view f (s.code g m v z*s.length i)

theorem context {s : Screen} {i g m v z : Nat} {P : Prefixes} {mem : Mem}
    (hg : g < s.a.b.p.G) (hm : m < s.rad) (hv : v < s.rad) (hz : z < s.seeds)
    (hs : Agrees (s.space i) mem (s.block P i)) (side : Bool) :
    Agrees (s.length i) (s.addr i mem side g m v z)
      ((s.stage i).answers (if side then s.right P i g m z else s.left P i g m v z)) := by
  have he : s.pane P i side (s.code g m v z) =
      (if side then s.right P i g m z else s.left P i g m v z) := by
    simp only [pane,code,pair_fst hz,pair_snd hz,pair_fst hv,pair_snd hv,pair_fst hm,pair_snd hm]
  have hc : s.code g m v z < s.contexts := pair_lt (pair_lt (pair_lt hg hm) hv) hz
  rw [← he]
  cases side
  · exact pack_at (left_part (right_part hs)) hc
  · exact pack_at (right_part (right_part hs)) hc

theorem level_ok {s : Screen} {i g h : Nat} {P : Prefixes} {mem : Mem}
    (hg : g < s.a.b.p.G) (hh : h < s.a.b.p.G) (hi : i < s.rounds)
    (hs : Agrees (s.space i) mem (s.block P i)) (c : Nat) :
    let m := s.modulus P g h c
    let v := c%m
    let z := s.salt P i g h c
    (s.stage i).Ready (s.n i) (s.X P g h c i) (s.Y P g h c i) mem
      (s.addr i mem false g m v z) (s.addr i mem true h m v z) := by
  have hm : 0 < s.modulus P g h c ∧ s.modulus P g h c < s.rad := mod_range s.ηp _ _ _ _
  have hv := Nat.lt_trans (Nat.mod_lt c hm.1) hm.2
  have hz : s.salt P i g h c < s.seeds := seed_bound ..
  exact ⟨left_part hs,context hg hm.2 hv hz hs false,context hh hm.2 hv hz hs true,
    fun k => (s.bounds P hi g h c k).1,fun k => (s.bounds P hi g h c k).2⟩



def width (s : Screen) := 2+s.rounds
def constants (s : Screen) (P : Prefixes) (g h z : Nat) :=
  let c := s.a.cut P g h z
  let m := s.modulus P g h c
  append 2 (fun j => if j = 0 then m else (c%m : Nat))
    (fun i => s.salt P i g h c)

def rowSize (s : Screen) := s.a.b.p.G*(4*s.width)
def directory (s : Screen) := s.a.b.p.G*s.rowSize
def listings (s : Screen) (P : Prefixes) :=
  pack s.rowSize fun g => pack (4*s.width) fun h => pack s.width (s.constants P g h)

def get (s : Screen) (mem : Mem) (g h z : Nat) :=
  view (view (view mem (g*s.rowSize)) (h*(4*s.width))) (z*s.width)

def parts (s : Screen) := storage s.rounds s.space
def words (s : Screen) := s.directory+(s.parts+(s.shape s.rounds).cells)

def write (s : Screen) (P : Prefixes) :=
  append s.directory (s.listings P)
    (append s.parts (assemble s.rounds s.space (s.block P)) (s.shape s.rounds).table)

def wires (s : Screen) (mem : Mem) (g h z : Nat) : Sift.Wires :=
  let f := s.get mem g h z
  let p := view mem s.directory
  let blocks := atIndex s.rounds p
  let m := (f 0).toNat
  let v := (f 1).toNat
  let seed := fun i => (view f 2 i).toNat
  ⟨blocks,fun i => s.addr i (blocks i) false g m v (seed i),
    fun i => s.addr i (blocks i) true h m v (seed i),view p s.parts⟩

theorem wires_ok {s : Screen} {g h z : Nat} {P : Prefixes} {mem : Mem}
    (hg : g < s.a.b.p.G) (hh : h < s.a.b.p.G) (hz : z < 4)
    (hm : Agrees s.words mem (s.write P)) (S : Mask) :
    s.circuit.Ready (s.wires mem g h z) (s.input P g h (s.a.cut P g h z) S) := by
  have hx : Agrees s.width (s.get mem g h z) (s.constants P g h z) :=
    pack_at (pack_at (pack_at (left_part hm) hg) hh) hz
  let c := s.a.cut P g h z
  let m := s.modulus P g h c
  have h₀ : (s.get mem g h z 0).toNat = m := by rw [hx _ (by unfold width; omega)]; rfl
  have h₁ : (s.get mem g h z 1).toNat = c%m := by rw [hx _ (by unfold width; omega)]; rfl
  refine ⟨?_,right_part (right_part hm)⟩
  intro i hi
  have hs : (view (s.get mem g h z) 2 i).toNat = s.salt P i g h c := by
    dsimp only [width,constants] at hx
    rw [right_part hx i (show i < s.rounds from hi)]; rfl
  dsimp only [wires]
  rw [h₀,h₁,hs]
  exact level_ok hg hh hi (index_ok (left_part (right_part hm)) hi) c

end Screen

end RangeMode.Sweep
