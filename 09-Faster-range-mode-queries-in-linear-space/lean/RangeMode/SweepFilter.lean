module

public import RangeMode.SweepWires

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Screen

def stream (s : Screen) (S : Mask) := Sift.initial (s.shape 0) S
def listSize (s : Screen) := 32*s.B
def codes (s : Screen) (S : Mask) := Sift.write (s.n 0) (s.stream S)

theorem read_ok {s : Screen} {S : Mask} {m : Mem} (hs : s.Small S)
    (hm : Agrees s.listSize m (s.codes S)) :
    let v := Sift.read (s.n 0) m
    v.time ≤ 2048*s.B ∧ Sift.Fits (s.shape 0) (s.n 0) S v.val := by
  have h := initial_cost hs
  have hh : Agrees (Sift.used (s.n 0) (s.stream S)) m (s.codes S) :=
    fun i hi => hm i (Nat.lt_of_lt_of_le hi h)
  obtain ⟨he,ht⟩ := Sift.read_ok hh
  refine ⟨Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left _ h) (by rw [← Nat.mul_assoc]; exact Nat.le_refl _)),?_⟩
  intro i hi
  rw [he i hi]
  exact Sift.initial_ok _ _ _ _ hi

def compute (s : Screen) (P : Prefixes) (mem : Mem) (w : Sift.Stream) (i j z : Nat) :=
  s.circuit.run (s.wires mem (s.a.b.anchor i) (s.a.b.anchor j) z) w (score P i j)

def query (s : Screen) (P : Prefixes) (mem m : Mem) (i j : Nat) : Work Nat :=
  let v := Sift.read (s.n 0) m
  let f := s.compute P mem v.val i j
  let u := Directory.champion (fun z => score P i j (f z).val) 4
  ⟨(f u).val,128+v.time+total 4 (fun z => 1024+(f z).time)⟩

theorem query_ok {s : Screen} {P : Prefixes} {mem m : Mem} {i j : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hi : i < s.a.b.Q) (hj : j < s.a.b.Q)
    (hgood : s.a.escape P (s.a.b.anchor i) (s.a.b.anchor j) ≤ s.B) (hs : s.Small S)
    (hm : Agrees s.words mem (s.write P)) (hw : Agrees s.listSize m (s.codes S)) :
    let v := s.query P mem m i j
    v.time ≤ 1700000*s.B ∧
    ∀ k < s.U, S k → s.a.free P (s.a.b.anchor i) k →
      (s.a.graph P).edge (s.a.b.anchor i) (s.a.b.anchor j) k →
        score P i j k ≤ score P i j v.val := by
  obtain ⟨ht,hv⟩ := read_ok hs hw
  have h (z : Nat) (hz : z < 4) := Sift.Circuit.run_ok
    (wires_ok (Frame.anchor_lt hi) (Frame.anchor_lt hj) hz hm S)
    hv (budget hp hz hgood hs) (score P i j)
  let f := s.compute P mem (Sift.read (s.n 0) m).val i j
  constructor
  · have he : total 4 (fun z => 1024+(f z).time) ≤ 4*(1024+400000*s.B) :=
      total_bound fun z hz => Nat.add_le_add_left (h z hz).1 _
    change 128+(Sift.read (s.n 0) m).time+total 4 (fun z => 1024+(f z).time) ≤ _
    have := s.bp; omega
  · intro k hk hk' hf he
    obtain ⟨z,hz,hx⟩ := (s.a.edge_iff ..).mp he
    have hd : score P i j k ≤ score P i j (f z).val :=
      (h z hz).2.2 k hk hk' (fun i _ => hit hf hx i)
    exact Nat.le_trans hd ((Directory.champion_spec (by decide : 0 < 4)
      (fun z => score P i j (f z).val)).2 z hz)

end Screen

end RangeMode.Sweep
