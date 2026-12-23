module
public import Two.Greedy

@[expose] public section
namespace Two

/-- The occurrences can be listed in execution order on two machines.
The finish of each earlier job is at most the start of each later one. -/
def Scheduled (p : List Job) : Prop :=
  ∃ a b, p.Perm (a ++ b) ∧ a.Pairwise (fun i j => i.r ≤ j.l) ∧
    b.Pairwise (fun i j => i.r ≤ j.l)

theorem quiet {p : List Job} {t : Nat} (h : ∀ i ∈ p, t < i.l) : depth p t = 0 := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [depth_cons,ih (fun j m => h j (.tail _ m)),
      ite_eq_right (fun f => Nat.not_le_of_lt (h i (.head _)) f.1)]

theorem single_depth {a : List Job} (o : a.Pairwise (fun i j => i.r ≤ j.l)) :
    ∀ t, depth a t ≤ 1 := by
  induction a with
  | nil => exact fun _ => Nat.zero_le _
  | cons i a ih =>
    have r := List.pairwise_cons.mp o
    intro t
    rw [depth_cons]
    split
    next hi =>
      rw [quiet (fun j m => Nat.lt_of_lt_of_le hi.2 (r.1 j m))]
      decide
    next => exact ih r.2 t

theorem covered {a : List Job} {j : Job} (m : j ∈ a) (v : j.l < j.r) :
    1 ≤ depth a j.l := by
  induction a with
  | nil => contradiction
  | cons i a ih =>
    rcases List.mem_cons.mp m with h|h
    · subst i
      rw [depth_cons,ite_eq_left ⟨Nat.le_refl _,v⟩]
      omega
    exact Nat.le_trans (ih h) depth_ge

theorem disjoint_order {a : List Job} (o : a.Pairwise (fun i j => i.l ≤ j.l))
    (v : Valid a) (d : ∀ t, depth a t ≤ 1) : a.Pairwise (fun i j => i.r ≤ j.l) := by
  induction a with
  | nil => exact .nil
  | cons i a ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp o
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih g (fun j m => v j (.tail _ m)) (fun t => Nat.le_trans depth_ge (d t))⟩
    intro j m
    apply Nat.le_of_not_gt
    intro h
    have e := d j.l
    rw [depth_cons,ite_eq_left ⟨f _ m,h⟩] at e
    have := covered m (v _ (.tail _ m))
    omega

theorem arrange {a : List Job} (v : Valid a) (d : ∀ t, depth a t ≤ 1) :
    ∃ b, a.Perm b ∧ b.Pairwise (fun i j => i.r ≤ j.l) := by
  let cmp := fun i j : Job => decide (i.l ≤ j.l)
  have eq := List.mergeSort_perm a cmp
  have o := List.pairwise_mergeSort (le:=cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) a
  exact ⟨_,eq.symm,disjoint_order (by simpa [cmp] using o)
    (fun j m => v j (eq.mem_iff.mp m))
    (fun t => by rw [depth_perm eq]; exact d t)⟩

theorem chronological (p : List Job) (v : Valid p) : Feasible p ↔ Scheduled p := by
  refine ⟨fun f => ?_,?_⟩
  · obtain ⟨a,b,q,x,y⟩ := (schedule_iff p v).mp f
    obtain ⟨a',u,r⟩ := arrange (fun i m =>
      v i (q.mem_iff.mpr (List.mem_append_left b m))) x
    obtain ⟨b',w,s⟩ := arrange (fun i m =>
      v i (q.mem_iff.mpr (List.mem_append_right a m))) y
    exact ⟨a',b',q.trans (u.append w),r,s⟩
  rintro ⟨a,b,q,x,y⟩
  exact sched_feasible ⟨a,b,q,single_depth x,single_depth y⟩

end Two
