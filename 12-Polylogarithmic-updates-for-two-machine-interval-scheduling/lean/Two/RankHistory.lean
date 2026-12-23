module

public import Two.RankDepth

@[expose] public section

namespace Two.Ordered
variable {α : Type} {xs : List α} {s : List (Job α)} {u : Request α}

def supplied : Request α → List α
  | .insert j => [j.id,j.l,j.r]
  | .erase i => [i]

def Present (xs : List α) : Request α → Prop
  | .insert j => Contains xs j
  | .erase i => i ∈ xs

def Future (xs : List α) (us : List (Request α)) : Prop := ∀ u ∈ us, Present xs u

theorem support (s : List (Job α)) (us : List (Request α)) : ∃ xs, Live xs s ∧ Future xs us := by
  refine ⟨keys s ++ us.flatMap supplied,?_,?_⟩
  · intro j m
    obtain ⟨a,b,c⟩ := live_keys s j m
    exact ⟨List.mem_append_left _ a,List.mem_append_left _ b,List.mem_append_left _ c⟩
  · intro u m
    have q : ∀ x ∈ supplied u, x ∈ keys s ++ us.flatMap supplied :=
      fun x r => List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,m,r⟩)
    cases u with
    | insert j => exact ⟨q _ (by simp [supplied]),q _ (by simp [supplied]),q _ (by simp [supplied])⟩
    | erase i => exact q _ (by simp [supplied])

theorem Live.step [DecidableEq α] (h : Live xs s) (a : Present xs u) : Live xs (u.apply s) := by
  intro j m
  cases u with
  | insert i =>
    rcases List.mem_cons.mp m with rfl|r
    · exact a
    · exact h j r
  | erase i => exact h j (List.mem_filter.mp m).1

variable [LE α] [DecidableLE α] [Std.IsLinearOrder α]

def rename (xs : List α) : Request α → Two.Request
  | .erase i => .erase (rank xs i)
  | .insert j => .insert (encode xs j)

theorem handle {i : α} (h : Live xs s) (e : i ∈ xs) :
    rank xs i ∈ (s.map (encode xs)).map Two.Job.id ↔ i ∈ s.map Job.id := by
  rw [List.map_map, List.mem_map, List.mem_map]
  exact exists_congr fun j => and_congr_right fun m => rank_eq (h j m).1 e

theorem apply_rename [DecidableEq α] (h : Live xs s) (e : Present xs u) :
    (rename xs u).apply (s.map (encode xs)) = (u.apply s).map (encode xs) := by
  cases u with
  | insert => rfl
  | erase i =>
    simp only [rename,Two.Request.apply,Request.apply,List.filter_map]
    apply congrArg (List.map (encode xs))
    apply List.filter_congr
    intro j m
    simp [Function.comp_apply,encode,Ne,rank_eq (h j m).1 (show i ∈ xs from e)]

variable [LT α] [Std.LawfulOrderLT α]

theorem clean_encode (h : Live xs s) (g : Clean s) : Two.Clean (s.map (encode xs)) := by
  refine ⟨?_,valid_encode h g.2⟩
  rw [List.map_map]
  have p := List.pairwise_map.mp g.1
  apply List.pairwise_map.mpr
  exact p.imp_of_mem fun {a b} i j c e => c ((rank_eq (h a i).1 (h b j).1).mp e)

theorem legal_rename (h : Live xs s) (e : Present xs u) (g : RawLegal s u) :
    Two.RawLegal (s.map (encode xs)) (rename xs u) := by
  cases u with
  | erase i => exact (handle h (show i ∈ xs from e)).mpr g
  | insert j =>
    change Contains xs j at e
    exact ⟨fun i => g.1 ((handle h e.1).mp i), (rank_lt e.2.2).mpr g.2⟩

theorem fit_rename [DecidableEq α] {us : List (Request α)} {n : Nat}
    (h : Live xs s) (e : Future xs us) (g : TracesFit n s us) :
    Two.TracesFit n (s.map (encode xs)) (us.map (rename xs)) := by
  induction us generalizing s with
  | nil => simpa [Two.TracesFit,TracesFit] using g
  | cons u us ih =>
    have a := e u List.mem_cons_self
    rw [List.map_cons,Two.TracesFit,apply_rename h a]
    exact ⟨by simpa using g.1,legal_rename h a g.2.1,
      ih (h.step a) (fun v m => e v (List.mem_cons_of_mem _ m)) g.2.2⟩

end Two.Ordered
