module

public import Interval.Slots

@[expose] public section

/-!
A relabeling transaction. Encoded jobs may temporarily use different
embeddings. Legal integer edits still suffice, and only the answer after
the whole transaction is used.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

variable {i : Job τ.T} {k n c : Nat} {xs ys : Pool τ.T}
  {p : Params} {s : Fast.Store} {f g : Job τ.T → Job}

theorem swap_order {xs ys : Pool} (h : Fast.Invariant p xs s c) (perm : xs.Perm ys) :
    Fast.Invariant p ys s c := by
  obtain ⟨v, b, y, z, good, same⟩ := h
  exact ⟨⟨(perm.map _).nodup v.1, by rw [← perm.length_eq]; exact v.2.1,
      fun j m => v.2.2 j (perm.symm.subset m)⟩,
    fun j m => b j (perm.symm.subset m), y, z, good.perm perm, same⟩

def Keyed (f : Job τ.T → Job) := ∀ i, (f i).key = i.key

theorem Keyed.keys (h : Keyed f) (xs : Pool τ.T) :
    (xs.map f).map Job.key = xs.map Job.key := by unfold Keyed at h; simp [Function.comp_def, h]

theorem Keyed.without_map (h : Keyed f) (k : Nat) (xs : Pool τ.T) :
    without (xs.map f) k = (without xs k).map f := by
  unfold without
  induction xs with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.filter_cons, h j, ih]
    split <;> rfl

def alter (f g : Job τ.T → Job) (k : Nat) (j : Job τ.T) := if j.key = k then g j else f j

theorem Keyed.alter (hf : Keyed f) (hg : Keyed g) (k : Nat) :
    Keyed (OrderedKeys.alter f g k) := by
  intro i
  unfold OrderedKeys.alter
  split
  · exact hg i
  · exact hf i

theorem move_one (hf : Keyed f) (g : Job τ.T → Job)
    (v : Valid n xs) (mem : i ∈ xs) :
    (g i :: without (xs.map f) i.key).Perm (xs.map (alter f g i.key)) := by
  rw [hf.without_map]
  have change : (without xs i.key).map f = (without xs i.key).map (alter f g i.key) := by
    apply List.map_congr_left
    intro j m
    have ne : j.key ≠ i.key := bne_iff_ne.mp (List.mem_filter.mp m).2
    simp [alter, ne]
  have order : (i :: without xs i.key).Perm xs := by
    obtain ⟨u, z, eq, cut⟩ := unique_removal v.1 mem
    rw [cut, eq]
    exact List.perm_middle.symm
  rw [change]
  have moved := order.map (alter f g i.key)
  rw [List.map_cons] at moved
  simpa [alter] using moved

def budget (p : Params) := 4 * Fast.budget p.w

def peak (p : Params) := 2048 * Fast.scale p.w p.n

def merge {S} (u v : Result S) : Result S :=
  ⟨v.state, v.answer, u.work+v.work, max u.peak v.peak⟩

def replace (p : Params) (s : Fast.Store) (j : Job) : Result Fast.Store :=
  let deleted := Fast.advance p s (.del j.key)
  merge deleted (Fast.advance p deleted.state (.put j))

theorem replace_ok (hf : Keyed f) (hg : Keyed g) (v : Valid p.n xs) (mem : i ∈ xs)
    (b : (g i).r < 2^p.w) (inv : Fast.Invariant p (xs.map f) s c) :
    let done := replace p s (g i)
    (∃ c', Fast.Invariant p (xs.map (alter f g i.key)) done.state c' ∧
      done.work + c' ≤ c + 2*budget p) ∧ done.peak ≤ peak p := by
  have member : f i ∈ xs.map f := List.mem_map_of_mem mem
  have present : Allowed p (xs.map f) (.del (g i).key) :=
    ⟨List.mem_map.mpr ⟨f i, member, (hf i).trans (hg i).symm⟩, True.intro⟩
  obtain ⟨_, before, cd, deleted, bill⟩ := Fast.advance_ok inv present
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
  obtain ⟨_, after, cp, putDone, pay⟩ := Fast.advance_ok deleted put
  have sorted := swap_order putDone pm
  refine ⟨⟨cp, ?_, ?_⟩, Nat.max_le.mpr ⟨before,after⟩⟩
  · rw [hg i] at sorted
    simp only [replace, merge, hg i]
    exact sorted
  · simp only [replace, merge, budget]
    omega

end Interval.OrderedKeys
