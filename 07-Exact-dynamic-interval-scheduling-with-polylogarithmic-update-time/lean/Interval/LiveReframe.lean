module

public import Interval.LiveEvacuate

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree)
variable {τ : Domain}


def reframe (w : Params) (a : Path) (t' : Tree τ) : Frames τ → Update τ
  | [] => ⟨[],1,1,0⟩
  | b :: bs =>
    let tail := reframe w a t' bs
    let z := relocate w none a t' b.patch (current tail.frames)
    ⟨⟨b.rank,z.patch⟩ :: tail.frames,1+z.work+tail.work,1+z.heap+tail.heap,max z.temp tail.temp⟩

def moveFee (len k : Nat) := 3+len+2048*(k+1)

variable {X : Times τ} {w : Params} {a : Path} {t t' : Tree τ}
  {s : Frames τ} {p : Pool τ.T} {k age c r : Nat}

theorem reframe_step {x y l u m cl cb d cn len z : Nat}
    (base : x + block w*cb ≤ block w*(1+moveFee len k*l + unit (Direct.height w.w)*u+cn))
    (top : y + block w*cl ≤ block w*(moving (Direct.height w.w) k len m+d))
    (ec : c=cl+cb) (sum : m+u=z) :
    1+y+x+block w*c ≤ block w*(1+moveFee len k*(l+1) + unit (Direct.height w.w)*z + (d+cn)) := by
  have eq :
      1 + moveFee len k * (l+1) + unit (Direct.height w.w)*z+(d+cn) =
      1 + (moving (Direct.height w.w) k len m+d) +
        (1+moveFee len k*l + unit (Direct.height w.w)*u+cn) := by
    rw [← sum,Nat.mul_add (unit _),Nat.mul_succ]
    unfold moveFee moving; omega
  rw [ec,eq,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have := block_pos w
  omega

theorem reframe_ok (world : World w X) (plan : Changes t t' a k)
    (after : Region X none t' p) (ch : Chain X t age s p c)
    (short : t.height ≤ Direct.height w.w) (small : t'.height ≤ Direct.height w.w)
    (bal : t.balanced) (newBal : t'.balanced) (size : t'.size ≤ 2*w.n)
    (lay : Layout w.w r s) (rank : age ≤ 2^r) :
    let z := reframe w a t' s
    Shrunk s z.frames ∧ ∃ d, Chain X t' age z.frames p d ∧
      z.work + block w*c ≤ block w*(1+moveFee a.length k*s.length+
        unit (Direct.height w.w)*affected a t p + d) ∧
      z.heap ≤ 1+grants w s ∧ z.temp ≤ 3*p.length := by
  induction s generalizing age p c r with
  | nil =>
    refine ⟨.nil,0,⟨after,ch.2.1,rfl⟩,?_,Nat.le_refl _,Nat.zero_le _⟩
    have := block_pos w
    rw [ch.2.2]
    simp only [reframe,Nat.mul_add,Nat.mul_one,Nat.mul_zero]
    omega
  | cons b bs ih =>
    obtain ⟨before,f,A,cl,cb,prev,layer,space,eq⟩ := ch
    obtain ⟨lo,_,fit,tail⟩ := lay
    have young := Nat.le_trans rank (Nat.pow_le_pow_right (n:=2) (by decide) lo)
    obtain ⟨down,cn,base,pay,alloc,temp⟩ := ih (after.older f) prev tail (by rw [Nat.pow_succ]; omega)
    obtain ⟨D,d,fixed,keep,bill,heap,extra⟩ :=
      relocate_ok world plan before after layer base.index short small (Nat.le_refl _) bal newBal
    have load := frame_load before layer space fit young
    have used := heap.frame (nil_region after.axis) after newBal size load
    have amt := keep.size
    rw [reframe]
    refine ⟨.cons rfl ?_ down,d+cn,⟨after,f,D,d,cn,base,fixed,by omega,rfl⟩,?_,?_,?_⟩
    · simp only [Frame.items,fixed.here.payload.items (ord_jobs after.order X f),
        layer.here.payload.items (ord_jobs before.order X f)]
      exact Nat.le_refl _
    · exact reframe_step pay bill eq (affected_split X f a t p)
    · simp only [grants]; omega
    · have := split_length X f p
      dsimp only; omega

def rebuildRate (w : Params) := 8192*line w

theorem reframe_bound (world : World w X) (plan : Changes t t' a k)
    (after : Region X none t' p) (ch : Chain X t 0 s p c)
    (short : t.height ≤ Direct.height w.w) (small : t'.height ≤ Direct.height w.w)
    (bal : t.balanced) (newBal : t'.balanced) (size : t'.size ≤ 2*w.n)
    (lay : Layout w.w 0 s) :
    let z := reframe w a t' s
    Shrunk s z.frames ∧ ∃ d, Chain X t' 0 z.frames p d ∧
      z.work + block w*c ≤ block w*(rebuildRate w*(k+line w) + d) ∧
      z.heap ≤ 1+grants w s ∧ z.temp ≤ 3*p.length := by
  obtain ⟨shr,d,base,bill,heap,temp⟩ :=
    reframe_ok world plan after ch short small bal newBal size lay (Nat.zero_le _)
  refine ⟨shr,d,base,Nat.le_trans bill (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ d)),heap,temp⟩
  have low : 1 ≤ line w := Nat.succ_pos _
  have len : s.length ≤ 2*line w := by have := lay.length; unfold line; omega
  have path : 3+a.length ≤ 9*line w := by
    have := plan.length
    unfold Direct.height at short
    unfold line; omega
  have u : unit (Direct.height w.w) ≤ 112*line w := by unfold unit Direct.height line; omega
  have vol := Nat.mul_le_mul u (plan.charge ch.zone)
  have many := Nat.mul_le_mul
    (show moveFee a.length k ≤ 9*line w+2048*(k+1) by unfold moveFee; omega) len
  have lo : line w ≤ line w * line w := Nat.le_mul_of_pos_right _ low
  unfold rebuildRate
  rw [Nat.mul_comm _ (2*line w)] at many
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc, Nat.mul_left_comm (line w) 9,
    Nat.mul_left_comm (line w) 2048] at vol many ⊢
  omega

end Interval.Live
