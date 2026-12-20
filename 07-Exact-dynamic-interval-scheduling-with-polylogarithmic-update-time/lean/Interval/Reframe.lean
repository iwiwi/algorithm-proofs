module

public import Interval.DirectLayout

@[expose] public section

/-! Update every version in a single traversal of the stack, installing
the oldest version first. The volume term adds over the batches. -/
namespace Interval.Direct

open OrderedKeys (Tree Token finish)
variable {τ : Domain}

def reframe (w : Params) (a : Path) (t' : Tree τ) : Frames τ → Update τ
  | [] => ⟨[],1⟩
  | b :: bs =>
    let tail := reframe w a t' bs
    let z := relocate w none a t' b.patch (current tail.frames)
    ⟨⟨b.rank,z.patch⟩ :: tail.frames,1+z.work+tail.work⟩

variable {X : Times τ} {w : Params} {a : Path} {t t' : Tree τ}
  {s : Frames τ} {p : Pool τ.T} {k age c : Nat}

theorem reframe_ok (world : World w X) (plan : Changes t t' a k)
    (after : Region X none t' p) (ch : Chain X t age s p c)
    (short : t.height ≤ height w.w) (small : t'.height ≤ height w.w) :
    let r := reframe w a t' s
    Shrunk s r.frames ∧ ∃ d, Chain X t' age r.frames p d ∧
      r.work + d ≤ c+1+(3+a.length)*s.length+unit (height w.w)*affected a t p := by
  induction s generalizing age p c with
  | nil =>
    refine ⟨.nil,0,⟨after,ch.2.1,rfl⟩,?_⟩
    simp only [reframe,List.length_nil,Nat.mul_zero]; omega
  | cons b bs ih =>
    obtain ⟨before,f,A,cl,cb,prev,layer,space,eq⟩ := ch
    obtain ⟨down,cn,base,pay⟩ := ih (after.older f) prev
    obtain ⟨D,d,fixed,keep,bill⟩ := relocate_ok world plan before after layer base.index short small
    have amt := keep.size
    rw [reframe]
    refine ⟨.cons rfl ?_ down, d+cn, ⟨after,f,D,d,cn,base,fixed,by omega,rfl⟩,?_⟩
    · simp only [Frame.items,fixed.here.payload.items (ord_jobs after.order X f),
        layer.here.payload.items (ord_jobs before.order X f)]
      exact Nat.le_refl _
    · have sum := Nat.mul_le_mul_left (unit (height w.w))
        (Nat.le_of_eq (affected_split X f a t p))
      rw [Nat.mul_add] at sum
      simp only [List.length_cons,Nat.mul_succ]
      omega

theorem reframe_bound (world : World w X) (plan : Changes t t' a k)
    (after : Region X none t' p) (ch : Chain X t age s p c)
    (short : t.height ≤ height w.w) (small : t'.height ≤ height w.w) :
    let r := reframe w a t' s
    Shrunk s r.frames ∧ ∃ d, Chain X t' age r.frames p d ∧
      r.work + d ≤ c + factor w.w * (s.length + k + 1) + 1 := by
  obtain ⟨shrink,d,chain,bill⟩ := reframe_ok world plan after ch short small
  have pth := plan.length
  have cap := factor_covers w.w
  have volume := Nat.mul_le_mul (show unit (height w.w) ≤ factor w.w by omega)
    (plan.charge ch.zone)
  have depth := Nat.mul_le_mul_right s.length (show 3+a.length ≤ factor w.w by omega)
  rw [Nat.mul_succ] at volume
  refine ⟨shrink,d,chain,?_⟩
  rw [Nat.mul_succ,Nat.mul_add]; omega

end Interval.Direct
