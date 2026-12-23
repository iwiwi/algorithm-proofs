module

public import Convolution.Reserve.Colors

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

def remain (t : Block) := ways (t.a-t.x) (t.b-t.y) (t.c-t.z)
def chosen (t : Block) := ways t.x t.y t.z
def allWays (t : Block) := ways t.a t.b t.c

theorem block_balance (t : Block) (hf : 0 < t.freq) :
    t.count * (remain t * chosen t) = t.freq * allWays t := by
  obtain ⟨ha,hb,hc⟩ := t.feasible hf
  have e := balance (t.a-t.x) (t.b-t.y) (t.c-t.z) t.x t.y t.z
  rw [show (t.a-t.x+(t.b-t.y)+(t.c-t.z))+(t.x+t.y+t.z) = t.n by unfold Block.n; omega,
    Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.sub_add_cancel hc] at e
  exact e

theorem block_fee (t : Block) (hf : 0 < t.freq) :
    (t.cover 2).length * (remain t * chosen t) ≤ Block.slack t.n 2 * allWays t := by
  apply Nat.le_of_mul_le_mul_left _ hf
  rw [← Nat.mul_assoc,Nat.mul_comm t.freq]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (t.bound 2 hf))
  rw [Nat.mul_assoc,block_balance t hf,Nat.mul_left_comm]
  exact Nat.le_refl _

/-- A task has a mask of active coordinates, a suffix mask within those
coordinates, and a fixed disjoint pair on all the inactive coordinates. -/
abbrev Job := Mask × Mask × Pair

def outer (r : Profile) (t : SplitPlan) : Block := ⟨r.a,r.b,r.c,t.A+t.x,t.B+t.y,t.C+t.z⟩
def inner (t : SplitPlan) : Block := ⟨t.A+t.x,t.B+t.y,t.C+t.z,t.x,t.y,t.z⟩
def frozen (r : Profile) (t : SplitPlan) :=
  let u := outer r t
  colorings (u.a-u.x) (u.b-u.y) (u.c-u.z)
def jobs (r : Profile) (t : SplitPlan) : List Job :=
  cross ((outer r t).cover 2) (cross ((inner t).cover 2) (frozen r t))

variable {r : Profile} {t : SplitPlan} {p : Pattern}

theorem active (r : Profile) (t : SplitPlan) : (outer r t).d = t.n := by
  simp only [outer,Block.d]
  have := t.dim
  have := t.pre
  have := t.post
  have := t.inside
  omega

theorem inner_n (t : SplitPlan) : (inner t).n=t.n := active ⟨0,0,0,Nat.le_refl _⟩ t
theorem inner_d (t : SplitPlan) : (inner t).d=t.d := by
  simp only [inner,Block.d,t.inside,t.post]

theorem inner_pos (t : SplitPlan) : 0 < (inner t).freq :=
  Nat.mul_pos (Nat.mul_pos (binom_pos (Nat.le_add_left ..)) (binom_pos (Nat.le_add_left ..)))
    (binom_pos (Nat.le_add_left ..))

theorem outer_pos (h : winning p r.a r.b r.c) : 0 < (outer r (p.dims r.n)).freq := by
  let w := p.data
  let i := p.reps r.n
  have e : (w.a+w.x)*i ≤ r.a ∧ (w.b+w.x)*i ≤ r.b ∧ (w.a+w.z)*i ≤ r.c :=
    ⟨h.1,h.2.1,h.2.2.1⟩
  simp only [Nat.add_mul] at e
  exact Nat.mul_pos (Nat.mul_pos (binom_pos e.1) (binom_pos e.2.1)) (binom_pos e.2.2)

theorem inactive (h : 0 < (outer r t).freq) :
    let u := outer r t
    u.a-u.x+(u.b-u.y)+(u.c-u.z) = r.n-t.n := by
  have e := active r t
  obtain ⟨a,b,c⟩ := (outer r t).feasible h
  simp only [outer,Block.d,Profile.n] at *
  omega

theorem active_fee (r : Profile) (t : SplitPlan) :
    ((inner t).cover 2).length * volume t ≤ Block.slack t.n 2 * chosen (outer r t) := by
  have h := block_fee _ (inner_pos t)
  rw [inner_n] at h
  have e : remain (inner t) = ways t.A t.B t.C := by
    simp only [remain,inner,Nat.add_sub_cancel]
  rw [e] at h
  exact h

theorem job_fee (h : 0 < (outer r t).freq) :
    (jobs r t).length*volume t ≤
      Block.slack r.n 2 * Block.slack t.n 2 * ways r.a r.b r.c := by
  let a := outer r t
  let c := inner t
  have hf : (frozen r t).length ≤ remain a := count_colors ..
  have he : (a.cover 2).length*(remain a * chosen a) ≤ Block.slack r.n 2 * ways r.a r.b r.c :=
    block_fee _ h
  rw [jobs,length_cross,length_cross]
  calc
    _ = (a.cover 2).length*((frozen r t).length*((c.cover 2).length * volume t)) := by
      unfold a c; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hf (active_fee r t))
    _ = Block.slack t.n 2 * ((a.cover 2).length*(remain a*chosen a)) := by unfold a; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ he
    _ = _ := by ac_rfl

def loss (n : Nat) := Block.slack n 2*Block.slack n 2*quota n

theorem jobs_count (h : winning p r.a r.b r.c) :
    (jobs r (p.dims r.n)).length ≤ loss r.n * passes r.n := by
  let t := p.dims r.n
  have g : ways r.a r.b r.c ≤ quota r.n * passes r.n * volume t :=
    p.allowance (n := r.n) h.2.2.2
  apply Nat.le_of_mul_le_mul_right _ (positive t)
  apply Nat.le_trans (job_fee (outer_pos h))
  apply Nat.le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Block.slack_mono (p.dims_le r.n) 2)) g)
  unfold loss
  rw [← Nat.mul_assoc _ _ (volume t),← Nat.mul_assoc]
  exact Nat.le_refl _

end MSSC.Reserve
