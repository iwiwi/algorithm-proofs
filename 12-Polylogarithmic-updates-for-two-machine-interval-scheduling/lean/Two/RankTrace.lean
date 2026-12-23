module

public import Two.RankHistory
public import Two.ReplayRanks

@[expose] public section

namespace Two.Ordered

open RAM (Datum Value)

variable {α : Type} {xs : List α} {s : List (Job α)} {u : Request α}
  {A : Algorithm} {n R V b d w used total width : Nat} {z y : Value} {x : Datum α}
  [LE α] [DecidableLE α]

theorem rel_job {j : Job α} (h : Contains xs j) :
    Rel xs (RAM.rawJob (encode xs j)) (rawJob j) :=
  .pair (.sym h.1 rfl) (.pair (.sym h.2.1 rfl) (.sym h.2.2 rfl))

theorem rel_list (h : Live xs s) : Rel xs (RAM.rawList (s.map (encode xs))) (rawList s) := by
  induction s with
  | nil => exact .nil
  | cons j s ih =>
    exact .pair (rel_job (h j List.mem_cons_self)) (ih fun i m => h i (List.mem_cons_of_mem j m))

theorem rel_edit (e : Present xs u) : Rel xs (RAM.rawEdit (rename xs u)) (rawEdit u) := by
  cases u with
  | insert j => exact .pair .num (rel_job (show Contains xs j from e))
  | erase i => exact .pair .num (.sym e rfl)

variable [Std.IsLinearOrder α]

theorem recover_symbol {j : α} (m : j ∈ xs) (h : Rel xs (.sym (rank xs j)) x) : x = .sym j := by
  cases h with
  | sym n e => exact congrArg Datum.sym ((rank_eq m n).mp e).symm

theorem recover_job {j : Job α} (m : Contains xs j)
    (h : Rel xs (RAM.rawJob (encode xs j)) x) : x = rawJob j := by
  unfold RAM.rawJob at h
  cases h with
  | pair a b =>
    cases b with
    | pair c d =>
      rw [recover_symbol m.1 a,recover_symbol m.2.1 c,recover_symbol m.2.2 d]
      rfl

theorem recover_list (m : Live xs s) (h : Rel xs (RAM.rawList (s.map (encode xs))) x) :
    x = rawList s := by
  induction s generalizing x with
  | nil => cases h; rfl
  | cons j s ih =>
    simp only [List.map_cons,RAM.rawList] at h
    cases h with
    | pair a b =>
      rw [recover_job (m j List.mem_cons_self) a,ih (fun i u => m i (List.mem_cons_of_mem j u)) b]
      rfl

theorem lift_init (m : Live xs s) (o : RAM.Opened width A n (s.map (encode xs)) z b) :
    ∃ x, Opened width A n s x b ∧ Rel xs z x := by
  obtain ⟨t,p,r⟩ := o
  obtain ⟨a,q,h⟩ := lift_run p (rel_list m)
  exact ⟨a,⟨t,q,by simpa using r⟩,h⟩

variable [DecidableEq α]

/-- At a renewal the exported occurrences may have been permuted.
Lift the permutation first, then determine the actual output symbols. -/
theorem lift_edit (m : Live xs s) (e : Present xs u) (h : Rel xs z x)
    (p : RAM.Edited width A n (rename xs u) (s.map (encode xs)) z used y b w) :
    ∃ a, Edited width A n u s x used a b w ∧ Rel xs y a := by
  cases p with
  | keep r =>
    obtain ⟨_,g,c⟩ := lift_run r (.pair h (rel_edit e))
    cases c with
    | pair f v =>
      cases f
      exact ⟨_,.keep g,v⟩
  | renew r perm o =>
    obtain ⟨_,g,c⟩ := lift_run r (.pair h (rel_edit e))
    rw [apply_rename m e] at perm
    obtain ⟨jobs,k,rfl⟩ := perm_lift perm.symm rfl
    have live : Live xs jobs := fun j l => m.step e j (k.mem_iff.mpr l)
    cases c with
    | pair f v =>
      cases f
      rw [recover_list live v] at g
      obtain ⟨a,q,d⟩ := lift_init live o
      exact ⟨a,.renew g k.symm q,d⟩

variable [LT α] [DecidableLT α] [Std.LawfulOrderLT α]

omit [DecidableEq α] in
theorem lift_listing (m : Live xs s) (h : Rel xs z x)
    (c : RAM.Listed width A (s.map (encode xs)) z R d) : Listed width A s x R d := by
  obtain ⟨jobs,p,t,g,u,v,f,e,b⟩ := c
  obtain ⟨q,a,rfl⟩ := List.sublist_map_iff.mp v
  obtain ⟨l,w,rfl⟩ := perm_lift u rfl
  have k : Live xs l := fun j y => m.sub a _ (w.mem_iff.mpr y)
  obtain ⟨_,r,y⟩ := lift_run g h
  rw [recover_list k y] at r
  exact ⟨l,q,t,r,w,a,(feasible_encode k).mp f,by simpa using e,by simpa using b⟩

omit [DecidableEq α] in
theorem lift_count (m : Live xs s) (h : Rel xs z x)
    (c : RAM.Counted width A n (s.map (encode xs)) z R d) : Counted width A n s x R d := by
  obtain ⟨a,p,f,u,j⟩ := c
  obtain ⟨_,g,v⟩ := lift_run p h
  cases v
  exact ⟨a,g,maximum_origin m f,u,lift_listing m h j⟩

theorem lift_trace {us : List (Request α)} (m : Live xs s) (f : Future xs us) (h : Rel xs z x)
    (t : RAM.Trace width A n R V (s.map (encode xs)) (us.map (rename xs)) z used total) :
    Trace width A n R V s us x used total := by
  induction us generalizing s z x used total with
  | nil => exact t
  | cons u us ih =>
    have e := f u List.mem_cons_self
    rw [List.map_cons,RAM.Trace,apply_rename m e] at t
    obtain ⟨_,b,w,d,k,p,c,i,j,q⟩ := t
    obtain ⟨a,r,g⟩ := lift_edit m e h p
    rw [Trace]
    exact ⟨a,b,w,d,k,r,lift_count (m.step e) g c,i,j,
      ih (m.step e) (fun v y => f v (List.mem_cons_of_mem u y)) g q⟩

theorem transfer {k C : Nat} (p : RAM.SchedulesOnline A k C) : SchedulesOnline α A k C := by
  refine ⟨p.1,?_⟩
  intro n s us clean fit width lo hi
  obtain ⟨xs,m,e⟩ := support s us
  obtain ⟨z,b,d,t,o,c,i,f,q⟩ := p.2 n _ _ (clean_encode m clean) (fit_rename m e fit) width lo hi
  obtain ⟨x,u,h⟩ := lift_init m o
  exact ⟨x,b,d,t,u,lift_count m h c,by simpa using i,lift_trace m e h f,by simpa using q⟩

end Two.Ordered
