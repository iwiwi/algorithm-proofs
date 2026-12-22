module

public import Interval.InsertMeasure
public import Interval.FastResources

@[expose] public section

namespace Interval.OrderedKeys.Meter

variable {τ : Domain}
open Interval.Fast.Meter (advanceTicks advance_le)

/-- Native edit costs are counted even though intermediate answers
are not exposed to the user. -/
def replaceTicks (p : Params) (s : Fast.Store) (i : Job) :=
  1 + advanceTicks p s (.del i.key) +
      advanceTicks p (Fast.advance p s (.del i.key)).state (.put i)

/-- For each token use up to w+1 cases for a dictionary lookup and
two searches of the same maximum length to encode the current job.
Also budget the full lookup on misses. -/
def refreshTicks (p : Params) (dict : Slots τ) (g : Job τ.T → Job) :
    List (Token τ) → Fast.Store → Nat
  | [], _ => 1
  | t :: ts, s =>
    3 + 3*(p.w+1) +
    match hit p dict t with
    | none => refreshTicks p dict g ts s
    | some i => replaceTicks p s (g i) +
      refreshTicks p dict g ts (replace p s (g i)).state

variable {xs : Pool τ.T} {p : Params} {s : Fast.Store} {f g : Job τ.T → Job}
    {c : Nat} {dict : Slots τ} {queue : List (Token τ)} {i : Job τ.T}

theorem replace_le (hf : Keyed f) (hg : Keyed g) (v : Valid p.n xs) (mem : i ∈ xs)
    (b : (g i).r < 2^p.w) (inv : Fast.Invariant p (xs.map f) s c) :
    replaceTicks p s (g i) ≤ 1+64*(p.w+1)*(replace p s (g i)).work := by
  have member : f i ∈ xs.map f := List.mem_map_of_mem mem
  have present : Allowed p (xs.map f) (.del (g i).key) :=
    ⟨List.mem_map.mpr ⟨f i, member, (hf i).trans (hg i).symm⟩, True.intro⟩
  obtain ⟨_, _, cd, deleted, _⟩ := Fast.advance_ok inv present
  have pm := move_one hf g v mem
  rw [← hg i] at pm
  have put : Allowed p (applyEdit (xs.map f) (.del (g i).key)) (.put (g i)) := by
    have key : (g i).key < p.n := by rw [hg]; exact v.2.2 _ mem
    refine ⟨⟨key, ?_, ?_⟩, b⟩
    · intro stored
      obtain ⟨j, hj, e⟩ := List.mem_map.mp stored
      exact (bne_iff_ne.mp (List.mem_filter.mp hj).2) e
    · have len := pm.length_eq
      rw [List.length_cons, List.length_map] at len
      change (without (xs.map f) (g i).key).length < p.n
      have := v.2.1
      omega
  have a := advance_le inv present
  have z := advance_le deleted put
  simp only [replaceTicks, replace, merge, Nat.mul_add (64*(p.w+1))]
  omega

theorem refresh_le (v : Valid p.n xs) (link : Tracks p dict xs)
    (hf : Keyed f) (hg : Keyed g) (bound : Bounded p (xs.map g))
    (inv : Fast.Invariant p (xs.map f) s c) :
    refreshTicks p dict g queue s ≤
      1+8*(p.w+1)*queue.length+64*(p.w+1)*(refresh p dict g queue s).work := by
  induction queue generalizing s f c with
  | nil => simp [refreshTicks, refresh]
  | cons t ts ih =>
    simp only [refreshTicks, refresh, List.length_cons, Nat.mul_succ (8*(p.w+1))]
    cases e : hit p dict t with
    | none =>
      try simp only
      have := ih hf inv
      omega
    | some j =>
      obtain ⟨m, _⟩ := (hit_iff link v).mp e
      have small := bound (g j) (List.mem_map_of_mem m)
      have a := replace_le hf hg v m small inv
      obtain ⟨⟨cost, stage, _⟩, _⟩ := replace_ok hf hg v m small inv
      have next := ih (hf.alter hg _) stage
      change 3 + 3*(p.w+1) + (replaceTicks p s (g j) +
        refreshTicks p dict g ts (replace p s (g j)).state) ≤ _
      simp only [merge, Nat.mul_add (64*(p.w+1))]
      omega

/-- A state-passing order that keeps the two scalar charges, never an
array of intermediate versions. It computes exactly the previous
functional refresh, including its accumulated peak and work. -/
def loop (p : Params) (dict : Slots τ) (g : Job τ.T → Job) :
    List (Token τ) → Fast.Store → Nat → Nat → Result Fast.Store
  | [], st, a, b => ⟨st,0,a,b⟩
  | t :: ts, st, a, b =>
    match hit p dict t with
    | none => loop p dict g ts st a b
    | some j =>
      let z := replace p st (g j)
      loop p dict g ts z.state (a+z.work) (max b z.peak)

theorem loop_eq (p : Params) (dict : Slots τ) (g : Job τ.T → Job)
    (q : List (Token τ)) (st : Fast.Store) (a b : Nat) :
    loop p dict g q st a b = merge ⟨st,0,a,b⟩ (refresh p dict g q st) := by
  induction q generalizing st a b with
  | nil => simp [loop, refresh, merge]
  | cons t ts ih =>
    simp only [loop, refresh]
    cases hit p dict t with
    | none => exact ih st a b
    | some j =>
      simp only [ih, merge, Nat.add_assoc, Nat.max_assoc]

end Interval.OrderedKeys.Meter
