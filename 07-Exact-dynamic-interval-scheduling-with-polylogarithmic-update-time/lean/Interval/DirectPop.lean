module

public import Interval.Reframe

@[expose] public section

namespace Interval.Direct
open OrderedKeys (Tree Token)

variable {τ : Domain}

def liftDeletion (w : Params) (t : Tree τ) (i : Job τ.T)
    (b : Frame τ) (tail : Update τ) : Update τ :=
  let z := revise w none i t b.patch (current tail.frames)
  ⟨⟨b.rank,z.patch⟩ :: tail.frames,1+z.work+tail.work⟩

def pop (w : Params) (t : Tree τ) (i : Job τ.T) : Frames τ → Update τ
  | [] => ⟨[],1⟩
  | b :: bs =>
    let tail := if b.patch.bag.owns i t then ⟨bs,0⟩ else pop w t i bs
    liftDeletion w t i b tail

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Frames τ}
  {p q : Pool τ.T} {i : Job τ.T} {age c : Nat}

theorem excise_size (e : Excise p i q) : p.length = q.length+1 := by
  obtain ⟨a,b,rfl,rfl⟩ := e
  simp [Nat.add_assoc]

theorem pop_ok (world : World w X) (short : t.height ≤ height w.w)
    (ch : Chain X t age s p c) (e : Excise p i q) :
    let r := pop w t i s
    Shrunk s r.frames ∧ ∃ d, Chain X t (age+1) r.frames q d ∧
      r.work + d ≤ c + factor w.w*s.length := by
  induction s generalizing age p q c with
  | nil =>
    have := excise_mem e
    rw [ch.2.1] at this
    contradiction
  | cons b bs ih =>
    obtain ⟨zone,f,A,cl,cb,prev,layer,space,eq⟩ := ch
    have after := zone.remove e
    have find := layer.here.payload.find (List.filter_sublist.subset) zone (excise_mem e)
    have test : b.patch.bag.owns i t = true ↔ f (num X i) = true := by
      rw [find,localJobs,List.mem_filter,and_iff_right (excise_mem e)]
    let tail : Update τ := if b.patch.bag.owns i t then ⟨bs,0⟩ else pop w t i bs
    have info : Shrunk bs tail.frames ∧
        (localJobs X f q).length ≤ (localJobs X f p).length ∧
        (localJobs X f p).length ≤ (localJobs X f q).length+1 ∧
        ∃ cn, Chain X t (age+1+2^b.rank) tail.frames (older X f q) cn ∧
          tail.work + cn ≤ cb + factor w.w*bs.length := by
      unfold tail
      split
      next own =>
        have yes := test.mp own
        have size := excise_size (excise_pass (g := fun j => f (num X j)) e yes)
        have same : older X f p = older X f q :=
          excise_skip e (g := fun j => !f (num X j)) (by simp [yes])
        rw [same] at prev
        unfold localJobs
        exact ⟨.refl bs,by omega,by omega,cb,prev.later (by omega),by simp⟩
      next absent =>
        have no := Bool.eq_false_iff.mpr (mt test.mpr absent)
        have same : localJobs X f p = localJobs X f q :=
          excise_skip (g := fun j => f (num X j)) e no
        have cut : Excise (older X f p) i (older X f q) :=
          excise_pass (g := fun j => !f (num X j)) e (by simp [no])
        obtain ⟨shrink,d,next,bill⟩ := ih prev cut
        rw [show age + 2^b.rank + 1 = age + 1 + 2^b.rank by omega] at next
        rw [same]
        exact ⟨shrink,Nat.le_refl _,Nat.le_succ _,d,next,bill⟩
    obtain ⟨down,less,one,cn,base,bill⟩ := info
    obtain ⟨d,correct,_,_,pay⟩ := revise_ok world zone e layer base.index short
    have cap : 1 + Fast.fee (height w.w) ≤ factor w.w := by
      have := factor_covers w.w
      unfold unit at this
      omega
    change Shrunk (b::bs) (liftDeletion w t i b tail).frames ∧ _
    refine ⟨.cons rfl ?_ down, d+cn, ⟨after,f,_,d,cn,base,correct,?_,rfl⟩,?_⟩
    · simpa only [liftDeletion,Frame.items,
        correct.here.payload.items (ord_jobs after.order X f),
        layer.here.payload.items (ord_jobs zone.order X f)] using less
    · rw [List.length_cons]; omega
    · change (liftDeletion w t i b tail).work + (d+cn) ≤ c + factor w.w*(b::bs).length
      simp only [liftDeletion,List.length_cons,Nat.mul_succ]
      omega

end Interval.Direct
