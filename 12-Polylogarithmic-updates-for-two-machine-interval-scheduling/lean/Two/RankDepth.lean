module

public import Two.Rank
public import Two.Timeline

@[expose] public section

namespace Two.Ordered
variable {α : Type} {xs : List α} {s : List (Job α)}

/-- The support is allowed to contain repetitions and irrelevant keys. -/
def Contains (xs : List α) (j : Job α) : Prop := j.id ∈ xs ∧ j.l ∈ xs ∧ j.r ∈ xs

def Live (xs : List α) (s : List (Job α)) : Prop := ∀ j ∈ s, Contains xs j

def keys (s : List (Job α)) := s.flatMap fun j => [j.id,j.l,j.r]

theorem live_keys (s : List (Job α)) : Live (keys s) s := by
  intro j m
  exact ⟨List.mem_flatMap.mpr ⟨j,m,by simp⟩,
    List.mem_flatMap.mpr ⟨j,m,by simp⟩,List.mem_flatMap.mpr ⟨j,m,by simp⟩⟩

theorem Live.sub {p : List (Job α)} (h : Live xs s) (w : p.Sublist s) : Live xs p :=
  fun j m => h j (w.subset m)

theorem perm_lift {β : Type} {f : α → β} {l r : List β} (h : l.Perm r)
    {p : List α} (e : p.map f = l) : ∃ q, p.Perm q ∧ q.map f = r := by
  induction h generalizing p with
  | nil =>
    have u := List.map_eq_nil_iff.mp e
    subst p
    exact ⟨[],.nil,rfl⟩
  | cons b h ih =>
    obtain ⟨x,q,rfl,rfl,k⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨r,t,rfl⟩ := ih k
    exact ⟨x::r,.cons x t,rfl⟩
  | swap a b l =>
    obtain ⟨x,q,rfl,rfl,k⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨y,r,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp k
    exact ⟨y::x::r,.swap y x r,rfl⟩
  | trans _ _ ih jh =>
    obtain ⟨r,t,u⟩ := ih e
    obtain ⟨q,v,f⟩ := jh u
    exact ⟨q,t.trans v,f⟩

variable [LE α] [DecidableLE α]

def encode (xs : List α) (j : Job α) : Two.Job :=
  ⟨rank xs j.id,rank xs j.l,rank xs j.r⟩

variable [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

theorem valid_encode (h : Live xs s) (g : ∀ j ∈ s, j.l < j.r) :
    ∀ j ∈ s.map (encode xs), j.l < j.r := by
  intro j m
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
  exact (rank_lt (h i a).2.2).mpr (g i a)

omit [LT α] [Std.LawfulOrderLT α] in
theorem scheduled_encode (h : Live xs s) :
    Two.Scheduled (s.map (encode xs)) ↔ Scheduled s := by
  constructor
  · rintro ⟨a,b,p,u,v⟩
    obtain ⟨r,z,e⟩ := perm_lift p rfl
    obtain ⟨x,y,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    refine ⟨x,y,z,?_,?_⟩
    · exact (List.pairwise_map.mp u).imp_of_mem fun {i j} m _ w =>
        (rank_le (h i (z.mem_iff.mpr (List.mem_append_left y m))).2.2).mp w
    · exact (List.pairwise_map.mp v).imp_of_mem fun {i j} m _ w =>
        (rank_le (h i (z.mem_iff.mpr (List.mem_append_right x m))).2.2).mp w
  · rintro ⟨a,b,p,u,v⟩
    exact ⟨a.map (encode xs),b.map (encode xs), by simpa using p.map (encode xs),
      List.pairwise_map.mpr (u.imp fun m => rank_mono m xs),
      List.pairwise_map.mpr (v.imp fun m => rank_mono m xs)⟩

variable [DecidableLT α]

theorem depth_encode (h : Live xs s) (t : α) :
    Two.depth (s.map (encode xs)) (rank xs t) = depth s t := by
  rw [Two.depth, List.countP_map,depth]
  apply List.countP_congr
  intro j m
  simp [encode,rank_le (h j m).2.1,rank_lt (h j m).2.2]

theorem feasible_encode (h : Live xs s) :
    Two.Feasible (s.map (encode xs)) ↔ Feasible s := by
  constructor
  · intro f t
    rw [← depth_encode h]
    exact f _
  · intro f n
    rcases cut xs n xs with u|⟨t,v,u⟩
    · rw [Two.depth,List.countP_map]
      refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr ?_)) (Nat.zero_le 2)
      intro j m
      simp [encode,Nat.not_le_of_lt (u j.l (h j m).2.1)]
    · have cmp : ∀ x ∈ xs, rank xs x ≤ n ↔ rank xs x ≤ rank xs t :=
        fun x m => ⟨u x m, fun g => Nat.le_trans g v⟩
      have e : Two.depth (s.map (encode xs)) n = Two.depth (s.map (encode xs)) (rank xs t) := by
        simp only [Two.depth,List.countP_map]
        apply List.countP_congr
        intro j m
        simp only [Function.comp_apply,encode]
        simp only [← Nat.not_le,
          cmp j.l (h j m).2.1,cmp j.r (h j m).2.2]
      rw [e,depth_encode h]
      exact f t

theorem maximum_origin {k : Nat} (h : Live xs s) (w : Two.Maximum (s.map (encode xs)) k) :
    Maximum s k := by
  obtain ⟨⟨s',p,f,l⟩,best⟩ := w
  obtain ⟨t,m,rfl⟩ := List.sublist_map_iff.mp p
  refine ⟨⟨t,m,(feasible_encode (h.sub m)).mp f,by simpa using l⟩,?_⟩
  intro u a b
  simpa using best _ (a.map (encode xs)) ((feasible_encode (h.sub a)).mpr b)

theorem chronological (p : List (Job α)) (v : ∀ j ∈ p, j.l < j.r) : Feasible p ↔ Scheduled p := by
  have h := live_keys p
  rw [← feasible_encode h,← scheduled_encode h]
  exact Two.chronological _ (valid_encode h v)

end Two.Ordered
