module

public import RangeMode.Axis

@[expose] public section

/-! Composing a precomputed tensor with a restriction to a Cartesian
product of addresses and a decoder, without materializing dense
output-by-input coefficient arrays. -/
namespace RangeMode.Tensor
open Thin Digits

theorem push {l : Axis} {ls : List Axis} (hl : OK l) (hs : Good ls) {i : Nat}
    (hi : i < l.dst) (x : VectorI) :
    Agrees (dst ls) (view (run (l :: ls) x) (i * dst ls))
      (run ls (fun j => l.op (fun a => x (pair (src ls) a j)) i)) := by
  intro z hz
  change run (l :: ls) x (pair (dst ls) i z) = _
  simp only [run,pair_fst hz,pair_snd hz]
  exact linear_exchange (hl.2.2 i hi) (run_form hs hz) (fun a => view x (a*src ls))

structure Stage where
  prep : Axis
  take : Nat → Nat
  post : Axis
  goal : Axis

structure Fits (s : Stage) : Prop where
  pre : OK s.prep
  dec : OK s.post
  want : OK s.goal
  dim : s.prep.src = s.goal.src
  res : s.post.dst = s.goal.dst
  safe : ∀ i < s.post.src, s.take i < s.prep.dst
  exactAt : ∀ x i, i < s.goal.dst →
    s.post.op (fun a => s.prep.op x (s.take a)) i = s.goal.op x i

abbrev prep (ss : List Stage) := ss.map Stage.prep
abbrev post (ss : List Stage) := ss.map Stage.post
abbrev goal (ss : List Stage) := ss.map Stage.goal
def Sound (ss : List Stage) := ∀ a ∈ ss, Fits a

theorem sound_cons {s : Stage} {ss : List Stage} :
    Sound (s :: ss) ↔ Fits s ∧ Sound ss := by simp [Sound]

theorem sound_parts {ss : List Stage} (h : Sound ss) :
    Good (prep ss) ∧ Good (post ss) ∧ Good (goal ss) := by
  simp only [Good,prep,post,goal,List.forall_mem_map]
  exact ⟨fun s hs => (h s hs).pre,fun s hs => (h s hs).dec,fun s hs => (h s hs).want⟩

theorem sound_dims {ss : List Stage} (h : Sound ss) :
    src (prep ss) = src (goal ss) ∧ dst (post ss) = dst (goal ss) := by
  induction ss with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := sound_cons.mp h
    obtain ⟨ha,hb⟩ := ih ht
    simp only [prep,post,goal,List.map_cons,src,dst,hs.dim,hs.res] at *
    rw [ha,hb]
    exact ⟨rfl,rfl⟩

def address : List Stage → Nat → Nat
  | [], i => i
  | s :: ss, i => pair (dst (prep ss)) (s.take (i/src (post ss)))
      (address ss (i%src (post ss)))

theorem address_lt {ss : List Stage} (h : Sound ss) {i : Nat} (hi : i < src (post ss)) :
    address ss i < dst (prep ss) := by
  induction ss generalizing i with
  | nil => exact hi
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := sound_cons.mp h
    have hp := (good_sizes (sound_parts ht).2.1).1
    exact pair_lt (hs.safe _ ((Nat.div_lt_iff_lt_mul hp).mpr hi))
      (ih ht (Nat.mod_lt i hp))

def gather (ss : List Stage) (m : Mem) : VectorI := fun i => m (address ss i)

theorem gather_view {ss : List Stage} (s : Stage) (i : Nat) (m : Mem) :
    Agrees (src (post ss)) (view (gather (s :: ss) m) (i*src (post ss)))
      (gather ss (view m (s.take i * dst (prep ss)))) := by
  intro j hj
  change m (address (s :: ss) (pair (src (post ss)) i j)) = _
  rw [address,pair_fst hj,pair_snd hj]
  rfl

theorem decode_stage {ss : List Stage} {m x : VectorI} (h : Sound ss)
    (hm : Agrees (dst (prep ss)) m (run (prep ss) x)) :
    Agrees (dst (goal ss)) (run (post ss) (gather ss m)) (run (goal ss) x) := by
  induction ss generalizing m x with
  | nil => exact hm
  | cons s ss ih =>
    obtain ⟨hs,ht⟩ := sound_cons.mp h
    obtain ⟨hp,hd,hg⟩ := sound_parts ht
    obtain ⟨es,ed⟩ := sound_dims ht
    intro z hz
    have hz' := (Nat.div_lt_iff_lt_mul (good_sizes hg).2).mpr hz
    have ht' := Nat.mod_lt z (good_sizes hg).2
    let X : Matrix := fun a j => s.prep.op (fun k => x (pair (src (prep ss)) k j)) (s.take a)
    let D := dst (prep ss)
    have htensor : ∀ a < s.post.src,
        Agrees (dst (goal ss))
          (run (post ss) (view (gather (s :: ss) m) (a * src (post ss))))
          (run (goal ss) (X a)) := by
      intro a ha
      have hi := hs.safe a ha
      have ea : Agrees D (view m (s.take a * D)) (run (prep ss) (X a)) := by
        intro j hj
        exact (hm _ (pair_lt hi hj)).trans (push hs.pre hp hi x j hj)
      have e := run_congr hd (gather_view (ss := ss) s a m)
      rw [ed] at e
      exact fun j hj => (e j hj).trans (ih ht ea j hj)
    change run (s.post :: post ss) _ _ = run (s.goal :: goal ss) _ _
    rw [run,run,ed]
    apply Eq.trans ((hs.dec.2.2 _ (hs.res.symm ▸ hz')).1 _
      (fun a => run (goal ss) (X a) (z % dst (goal ss)))
      (fun a ha => htensor a ha _ ht'))
    dsimp only
    have hiz : z / dst (goal ss) < s.post.dst := hs.res.symm ▸ hz'
    rw [linear_exchange (hs.dec.2.2 _ hiz) (run_form hg ht') X]
    rw [linear_exchange (hs.want.2.2 _ hz') (run_form hg ht')
      (fun a => view x (a * src (goal ss)))]
    apply (run_form hg ht').1
    intro j _
    dsimp only [X]
    rw [hs.exactAt _ _ hz', es]
    rfl

end RangeMode.Tensor
