module

public import RangeMode.CrossRows

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe

def payloadSize (p : Grid) := p.cells+(1+(p.s.tabSize+p.storeSize))
def payload (p : Grid) (A : List Nat) : Mem :=
  append p.cells (p.memory A) (append 1 (fun _ => p.seed A)
    (append p.s.tabSize (p.s.tab (p.seed A)) (p.stores A)))

def clean (p : Grid) (m : Mem) (a : Positions.Access) (n i j : Nat) : Work Best :=
  let r := view m p.cells
  let tab := view r 1
  let t := p.binary m i j
  let q := p.look tab (view tab p.s.tabSize) (r 0).toNat t.val i j
  Work.charge (64+t.time) (p.decideBest m a n i j t.val q)

theorem clean_spec {p : Grid} {m : Mem} {A : List Nat} {a : Positions.Access} {i j : Nat}
    (hf : p.Funded) (hm : Agrees p.payloadSize m (p.payload A)) (ha : Positions.Correct A a)
    (hij : i ≤ j) (hj : j < p.Q) (hle : j*p.s.B ≤ A.length)
    (hc : p.s.top A i j ≤ p.F) (hn : p.flag A i j = false) :
    let out := p.clean m a A.length i j
    Opt A (i*p.s.B) (j*p.s.B) out.val ∧ out.time ≤ 6000*p.s.B := by
  have hb := p.s.hb
  have hi := Nat.lt_of_le_of_lt hij hj
  have h := left_part hm
  have hz := left_part (right_part hm) 0 (by decide)
  have ht := right_part (right_part hm)
  have hw := look_spec (left_part ht) (right_part ht) hij hj hc hn
  have hv := decideBest_spec h ha hi hj hle hc hw
  have hk := p.binary_cost hf.room m i j
  simp only [clean,hz,Int.toNat_natCast,binary_ok h hi hj,below hc]
  exact ⟨hv.1,Nat.le_trans (Nat.add_le_add_left hv.2 _) (by omega)⟩

def size (p : Grid) := p.dirSpace+p.payloadSize
def image (p : Grid) (A : List Nat) := append p.dirSpace (p.dir A) (p.payload A)
def readLow (p : Grid) (m : Mem) (a : Positions.Access) (n i j : Nat) : Work Best :=
  let u := p.lookup m i j
  Work.charge (32+u.time) (match u.val with
    | some b => ⟨b,1⟩
    | none => p.clean (view m p.dirSpace) a n i j)

theorem low_spec {p : Grid} {m : Mem} {A : List Nat} {a : Positions.Access} {i j : Nat}
    (h : p.Funded) (hn : A.length < p.reserve)
    (hm : Agrees p.size m (p.image A)) (ha : Positions.Correct A a)
    (hij : i ≤ j) (hj : j < p.Q) (hle : j*p.s.B ≤ A.length)
    (hc : p.s.top A i j ≤ p.F) :
    let out := p.readLow m a A.length i j
    Opt A (i*p.s.B) (j*p.s.B) out.val ∧ out.time ≤ 6200*p.s.B := by
  have hv := lookup_spec h hn (left_part hm) (Nat.lt_of_le_of_lt hij hj) hj
  have hk := lookup_time h m i j
  have hb := p.s.hb
  simp only [readLow]
  cases he : (p.lookup m i j).val with
  | some b =>
    rw [he] at hv
    exact ⟨hv,by dsimp only [Work.charge]; omega⟩
  | none =>
    rw [he] at hv
    have hx := clean_spec h (right_part hm) ha hij hj hle hc hv
    exact ⟨hx.1,Nat.le_trans (Nat.add_le_add_left hx.2 _) (by omega)⟩

end Grid

end RangeMode.Cross
