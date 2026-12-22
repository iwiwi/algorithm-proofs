module

public import RangeMode.SparsePassContext

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

def width (s : Band) := 2+s.rounds
def constants (s : Band) (P : Prefixes) (g h z : Nat) :=
  let c := s.a.cut P g h z
  let m := s.modulus P g h c
  append 2 (fun j => if j = 0 then m else (c%m : Nat))
    (fun i => s.salt P i g h c)

def rowSize (s : Band) := s.a.b.p.G*(4*s.width)
def directory (s : Band) := s.a.b.p.G*s.rowSize
def listings (s : Band) (P : Prefixes) :=
  pack s.rowSize fun g => pack (4*s.width) fun h => pack s.width (s.constants P g h)

def get (s : Band) (mem : Mem) (g h z : Nat) :=
  view (view (view mem (g*s.rowSize)) (h*(4*s.width))) (z*s.width)

def parts (s : Band) := storage s.rounds s.space
def words (s : Band) := s.directory+(s.parts+(s.shape s.rounds).cells)

def write (s : Band) (P : Prefixes) :=
  append s.directory (s.listings P)
    (append s.parts (assemble s.rounds s.space (s.block P)) (s.shape s.rounds).table)

def wires (s : Band) (mem : Mem) (g h z : Nat) : Sift.Wires :=
  let f := s.get mem g h z
  let p := view mem s.directory
  let blocks := atIndex s.rounds p
  let m := (f 0).toNat
  let v := (f 1).toNat
  let seed := fun i => (view f 2 i).toNat
  ⟨blocks,fun i => s.addr i (blocks i) false g m v (seed i),
    fun i => s.addr i (blocks i) true h m v (seed i),view p s.parts⟩

theorem wires_ok {s : Band} {g h z : Nat} {P : Prefixes} {mem : Mem}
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

end Band

end RangeMode.SparsePass
