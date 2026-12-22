module

public import RangeMode.ClipReply

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Panel

/-- Stream completed words to the output. The recursive call carries
the last partial word. -/
def loop (z : Panel) (m v : Mem) (i j : Nat) : Nat → Sift.Acc → Work Sift.Acc
  | 0, b => ⟨b,8⟩
  | k+1, b =>
    let y := z.lookup m i b.last (z.fetch v j)
    Work.charge (128+16*y.full.length) (z.loop m v i (j+1) k (b.join y))

theorem loop_time (z : Panel) (m v : Mem) (i j k : Nat) (b : Sift.Acc) :
    let y := z.loop m v i j k b
    y.time + 16*b.full.length = 8+128*k+16*y.val.full.length := by
  induction k generalizing j b with
  | zero => simp [loop]
  | succ k ih =>
    let u := z.lookup m i b.last (z.fetch v j)
    have hh := ih (j+1) (b.join u)
    let y := z.loop m v i (j+1) k (b.join u)
    change y.time + 16*(b.join u).full.length = 8+128*k+16*y.val.full.length at hh
    rw [Sift.Acc.join,List.length_append] at hh
    change 128+16*u.full.length+y.time+16*b.full.length =
      8+128*(k+1)+16*y.val.full.length
    omega

theorem loop_ok {z : Panel} {a : z.Map} {S : Mask} {m v : Mem} {i j k : Nat} {b : Sift.Acc}
    (hm : Agrees z.cells m a.write) (hv : Agrees (z.listWords S) v (z.writeList S))
    (hi : i < z.n) (hj : j+k ≤ z.count S)
    (hb : b.OK z.p) (he : b.text z.p = a.before S i j) :
    let u := (z.loop m v i j k b).val
    u.OK z.p ∧ u.text z.p = a.before S i (j+k) := by
  induction k generalizing j b with
  | zero => exact ⟨hb,he⟩
  | succ k ih =>
    obtain ⟨ho,hu⟩ := add_ok hm hv hi (by omega : j < z.count S) hb he
    rw [show j+(k+1)=j+1+k by omega]
    exact ih (by omega) ho hu

def Map.start {z : Panel} (a : z.Map) (i : Nat) := a.value (i*z.p.n)
def Map.table {z : Panel} (a : z.Map) :=
  append (z.n+1) (fun i => a.start i) a.write

def size (z : Panel) := z.n+1+z.cells
def idOf (z : Panel) (m v lut : Mem) (i : Nat) := z.get v lut (m i).toNat
def row (z : Panel) (m v lut : Mem) (i : Nat) : Work (List Nat) :=
  let j := z.idOf m v lut i
  let k := z.idOf m v lut (i+1)+1-j
  let y := z.loop (view m (z.n+1)) v i j k (Sift.Acc.blank z.p)
  ⟨y.val.finish,248+y.time⟩

theorem row_time (z : Panel) (m v lut : Mem) (i : Nat) :
    let y := z.row m v lut i
    y.time ≤ 256+128*(z.idOf m v lut (i+1)+1-z.idOf m v lut i)+16*y.val.length := by
  let j := z.idOf m v lut i
  let k := z.idOf m v lut (i+1)+1-j
  let y := z.loop (view m (z.n+1)) v i j k (Sift.Acc.blank z.p)
  have h : y.time+16*0=8+128*k+16*y.val.full.length :=
    z.loop_time (view m (z.n+1)) v i j k (Sift.Acc.blank z.p)
  change 248+y.time ≤ 256+128*k+16*y.val.finish.length
  rw [Sift.Acc.finish,List.length_append,List.length_singleton]; omega

end Panel

end RangeMode.Clip
