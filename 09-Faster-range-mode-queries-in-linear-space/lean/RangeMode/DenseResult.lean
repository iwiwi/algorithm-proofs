module

public import RangeMode.DenseWitness

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

def words (a : Ref.Core) := fieldWords a + area a
def image (a : Ref.Core) (P : Prefixes) :=
  append (fieldWords a) (write a P) (products a P)

def query (a : Ref.Core) (P : Prefixes) (m : Mem) (i j : Nat) : Work Nat :=
  let f := candidate a P (read a m) (view m (fieldWords a)) i j
  let z := Directory.champion (fun c => score P i j (f c).val) (classes a)
  ⟨(f z).val,128+total (classes a) (fun c => 1024+(f c).time)⟩

def time (a : Ref.Core) :=
  128+classes a * (1280+a.b.groups*a.b.P.time charge+1024*a.b.E)

theorem query_time (a : Ref.Core) (P : Prefixes) (m : Mem) (i j : Nat) :
    (query a P m i j).time ≤ time a := by
  let y := view m (fieldWords a)
  let x := read a m
  have ht (c : Nat) :
      total a.b.groups (fun d => (probe a P x y i j c d).time+128) ≤ a.b.groups*a.b.P.time charge :=
    total_bound fun _ _ => a.b.P.query_time _ _ _ _ _ _
  apply Nat.add_le_add_left
  apply total_bound; intro c _
  have he := ht c
  change 1024+(256+total a.b.groups (fun d => (probe a P x y i j c d).time+128)+1024*a.b.E) ≤ _
  omega

theorem query_ok {a : Ref.Core} {P : Prefixes} {m : Mem} {i j k : Nat}
    (hm : Agrees (words a) m (image a P))
    (hp : a.b.Monotone P) (hi : i < a.b.Q) (hj : j < a.b.Q) (hk : k < a.b.p.D)
    (hg : a.b.good P i j k) (hf : a.free P (a.b.anchor i) k = false) :
    score P i j k ≤ score P i j (query a P m i j).val := by
  obtain ⟨c,hc,he⟩ := selected (read_ok (left_part hm)) (right_part hm) hp hi hj hk hg hf
  let f := candidate a P (read a m) (view m (fieldWords a)) i j
  exact Nat.le_trans he ((Directory.champion_spec (cp a) (fun u => score P i j (f u).val)).2 c hc)

end RangeMode.Dense
