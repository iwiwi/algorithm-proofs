module

public import RangeMode.TwinBank

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

def ticket (p : Grid) (P : Prefixes) (g h z : Nat) : Mem :=
  fun i => if i = 0 then p.address P true g h z else
    if i = 1 then p.address P false g h z else p.seed P g h z

def room (p : Grid) := p.G*(p.G*(4*3))
def words (p : Grid) := p.room + (p.volume+p.volume)
def desk (p : Grid) (P : Prefixes) :=
  pack (p.G*(4*3)) fun g => pack (4*3) fun h => pack 3 (p.ticket P g h)

def write (p : Grid) (P : Prefixes) :=
  append p.room (p.desk P) (append p.volume (p.bank P true) (p.bank P false))

def get (p : Grid) (a : Mem) (f : Vec) (g h z : Nat) :=
  let u := view (view (view a (g*(p.G*(4*3)))) (h*(4*3))) (z*3)
  let b := view a p.room
  let l := view b ((u 0).toNat*p.bins.size)
  let r := view (view b p.volume) ((u 1).toNat*p.bins.size)
  Work.charge 128 (p.bins.run l r (u 2).toNat f)

theorem get_ok {p : Grid} (hsize : p.balanced) {P : Prefixes} {a : Mem} {g h z : Nat}
    (hp : p.a.b.Monotone P) (ha : Agrees p.words a (p.write P))
    (hg : g < p.G) (hh : h < p.G)
    (he : g ≤ h) (hl : p.lost P g h = false) (hz : z < 4) (f : Vec) :
    let v := p.get a f g h z
    v.time ≤ 128+120000000*p.B ∧ ∀ k < p.D, p.common P g h z k → f k ≤ f v.val := by
  have hx := assigned (left_part (right_part ha)) hg hh he hl z
  have hy := assigned (right_part (right_part ha)) hg hh he hl z
  obtain ⟨ht,hv⟩ := run hsize hp he hl hz hx hy f
  have hu := pack_at (pack_at (pack_at (left_part ha) hg) hh) hz
  simp only [get,hu 0 (by decide),hu 1 (by decide),hu 2 (by decide),ticket]
  exact ⟨Nat.add_le_add_left ht _,hv⟩

def query (p : Grid) (a : Mem) (f : Vec) (g h : Nat) :=
  Meet.race f (p.get a f g h) 4

theorem query_ok {p : Grid} (hsize : p.balanced) {P : Prefixes} {a : Mem} {g h : Nat}
    (hp : p.a.b.Monotone P) (ha : Agrees p.words a (p.write P))
    (hg : g < p.G) (hh : h < p.G)
    (he : g ≤ h) (hl : p.lost P g h = false) (f : Vec) :
    let v := p.query a f g h
    v.time ≤ 481000000*p.B ∧
      ∀ k < p.D, p.mask P true h g k → p.mask P false g h k →
      p.a.free P g k → (p.a.graph P).edge g h k → f k ≤ f v.val := by
  have hv (z : Nat) (hz : z < 4) := get_ok hsize hp ha hg hh he hl hz f
  constructor
  · have ht := total_bound (n := 4) (f := fun z => (p.get a f g h z).time)
      (fun i hi => (hv i hi).1)
    have hb : 0 < p.B := p.s.bp
    simp only [query,Meet.race]; omega
  intro k hk hm hn hf hh'
  obtain ⟨z,hz,hc⟩ := (p.a.edge_iff ..).mp hh'
  exact Nat.le_trans ((hv z hz).2 k hk (coincidence hm hn hf hc))
    (Meet.race_ok f (p.get a f g h) (by decide) z hz)

end Grid

end RangeMode.Twin
