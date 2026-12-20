module

public import Interval.LiveReframe

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}

def liftDeletion (w : Params) (t : Tree τ) (i : Job τ.T)
    (b : Frame τ) (tail : Update τ) : Update τ :=
  let z := revise w none i t b.patch (current tail.frames)
  ⟨⟨b.rank,z.patch⟩ :: tail.frames,1+Tick.owner i t+z.work+tail.work,1+z.heap+tail.heap,0⟩

def pop (w : Params) (t : Tree τ) (i : Job τ.T) : Frames τ → Update τ
  | [] => ⟨[],1,1,0⟩
  | b :: bs =>
    let tail := if b.patch.bag.owns i t then ⟨bs,0,0,0⟩ else pop w t i bs
    liftDeletion w t i b tail

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Frames τ}
  {p q : Pool τ.T} {i : Job τ.T} {age c r : Nat}

theorem pop_ok (world : World w X) (short : t.height ≤ Direct.height w.w)
    (bal : t.balanced) (size : t.size ≤ 2*w.n) (lay : Layout w.w r s) (rank : age ≤ 2^r)
    (ch : Chain X t age s p c) (e : Excise p i q) :
    let r := pop w t i s
    Shrunk s r.frames ∧ ∃ d, Chain X t (age+1) r.frames q d ∧
      r.work + block w*c ≤ block w*(Direct.factor w.w*s.length+d) ∧
      r.heap ≤ grants w s ∧ r.temp = 0 := by
  induction s generalizing r age p q c with
  | nil =>
    have := excise_mem e
    rw [ch.2.1] at this
    contradiction
  | cons b bs ih =>
    obtain ⟨zone,f,A,cl,cb,prev,layer,space,eq⟩ := ch
    obtain ⟨lo,_,fit,layout⟩ := lay
    have young := Nat.le_trans rank (Nat.pow_le_pow_right (n:=2) (by decide) lo)
    have after := zone.remove e
    have find := layer.here.payload.find (List.filter_sublist.subset) zone (excise_mem e)
    have test : b.patch.bag.owns i t = true ↔ f (num X i) = true := by
      rw [find,localJobs,List.mem_filter,and_iff_right (excise_mem e)]
    let tail : Update τ := if b.patch.bag.owns i t then ⟨bs,0,0,0⟩ else pop w t i bs
    have info : Shrunk bs tail.frames ∧
        (localJobs X f q).length ≤ (localJobs X f p).length ∧
        (localJobs X f p).length ≤ (localJobs X f q).length+1 ∧
        ∃ cn, Chain X t (age+1+2^b.rank) tail.frames (older X f q) cn ∧
          tail.work + block w*cb ≤ block w*(Direct.factor w.w*bs.length+cn) ∧ tail.heap ≤ grants w bs := by
      unfold tail
      split
      next own =>
        have yes := test.mp own
        have size := excise_size (excise_pass (g := fun j => f (num X j)) e yes)
        have same : older X f p = older X f q :=
          excise_skip e (g := fun j => !f (num X j)) (by simp [yes])
        rw [same] at prev
        unfold localJobs
        refine ⟨.refl bs,by omega,by omega,cb,prev.later (by omega),?_,Nat.zero_le _⟩
        dsimp only; rw [Nat.zero_add,Nat.mul_add]; omega
      next absent =>
        have no := Bool.eq_false_iff.mpr (mt test.mpr absent)
        have same : localJobs X f p = localJobs X f q :=
          excise_skip (g := fun j => f (num X j)) e no
        have cut : Excise (older X f p) i (older X f q) :=
          excise_pass (g := fun j => !f (num X j)) e (by simp [no])
        obtain ⟨shrink,d,next,bill,z,_⟩ := ih layout (by rw [Nat.pow_succ]; omega) prev cut
        rw [show age + 2^b.rank + 1 = age + 1 + 2^b.rank by omega] at next
        rw [same]
        exact ⟨shrink,Nat.le_refl _,Nat.le_succ _,d,next,bill,z⟩
    obtain ⟨down,less,one,cn,base,bill,z⟩ := info
    obtain ⟨d,correct,_,_,pay,heap⟩ := revise_ok world zone e layer base.index short (Nat.le_refl _)
    have load := frame_load zone layer space fit young
    have used := heap.frame zone after bal size load
    have cap : 1 + fee (Direct.height w.w) ≤ Direct.factor w.w := by
      unfold fee Direct.height Direct.factor
      omega
    have enough : 1+Tick.owner i t ≤ block w := by
      have := Tick.owner_le i t
      unfold Direct.height at short
      unfold block line
      omega
    change Shrunk (b::bs) (liftDeletion w t i b tail).frames ∧ _
    refine ⟨.cons rfl ?_ down, d+cn, ⟨after,f,_,d,cn,base,correct,?_,rfl⟩,?_,?_,rfl⟩
    · simpa only [liftDeletion,Frame.items,
        correct.here.payload.items (ord_jobs after.order X f),
        layer.here.payload.items (ord_jobs zone.order X f)] using less
    · rw [List.length_cons]; omega
    · change (liftDeletion w t i b tail).work + block w*c ≤
        block w*(Direct.factor w.w*(b::bs).length+(d+cn))
      have h := Nat.mul_le_mul_left (block w) cap
      simp only [liftDeletion,List.length_cons,eq,Nat.mul_succ (Direct.factor w.w),
        Nat.mul_add (block w),Nat.mul_one] at h pay bill ⊢
      omega
    · change (liftDeletion w t i b tail).heap ≤ grants w (b::bs)
      simp only [liftDeletion,grants]; omega

end Interval.Live
