module

public import RangeMode.SparsePassBudget

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

def seeds (s : Band) := 2^(2*s.t)
def contexts (s : Band) := s.a.b.p.G*s.Z*s.Z*s.seeds
def code (s : Band) (g m v z : Nat) := pair s.seeds (pair s.Z (pair s.Z g m) v) z

def pane (s : Band) (P : Prefixes) (i : Nat) (side : Bool) (q : Nat) :=
  let g := q/s.seeds/s.Z/s.Z
  let m := q/s.seeds/s.Z%s.Z
  let v := q/s.seeds%s.Z
  let z := q%s.seeds
  if side then s.right P i g m z else s.left P i g m v z

def length (s : Band) (i : Nat) := s.n i*(s.shape i).size
def cache (s : Band) (i : Nat) := s.contexts*s.length i
def rows (s : Band) (P : Prefixes) (i : Nat) (side : Bool) :=
  pack (s.length i) fun q => (s.stage i).answers (s.pane P i side q)
def space (s : Band) (i : Nat) := (s.stage i).cells+(s.cache i+s.cache i)
def block (s : Band) (P : Prefixes) (i : Nat) :=
  append (s.stage i).cells (s.stage i).table
    (append (s.cache i) (s.rows P i false) (s.rows P i true))

def addr (s : Band) (i : Nat) (mem : Mem) (side : Bool) (g m v z : Nat) : Mem :=
  let x := view mem (s.stage i).cells
  let f := if side then view x (s.cache i) else x
  view f (s.code g m v z*s.length i)

theorem context {s : Band} {i g m v z : Nat} {P : Prefixes} {mem : Mem}
    (hg : g < s.a.b.p.G) (hm : m < s.Z) (hv : v < s.Z) (hz : z < s.seeds)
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

theorem level_ok {s : Band} {i g h : Nat} {P : Prefixes} {mem : Mem}
    (hg : g < s.a.b.p.G) (hh : h < s.a.b.p.G) (hi : i < s.rounds)
    (hs : Agrees (s.space i) mem (s.block P i)) (c : Nat) :
    let m := s.modulus P g h c
    let v := c%m
    let z := s.salt P i g h c
    (s.stage i).Ready (s.n i) (s.X P g h c i) (s.Y P g h c i) mem
      (s.addr i mem false g m v z) (s.addr i mem true h m v z) := by
  have hm : 0 < s.modulus P g h c ∧ s.modulus P g h c < s.Z := mod_range s.tp _ _ _ _
  have hv := Nat.lt_trans (Nat.mod_lt c hm.1) hm.2
  have hz : s.salt P i g h c < s.seeds := seed_bound ..
  exact ⟨left_part hs,context hg hm.2 hv hz hs false,context hh hm.2 hv hz hs true,
    fun k => (s.bounds P hi g h c k).1,fun k => (s.bounds P hi g h c k).2⟩

end Band

end RangeMode.SparsePass
