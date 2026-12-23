module
public import Two.Frontier.TapeEdit
public import Two.Frontier.Order

@[expose] public section

namespace Two

open Machine Cell

variable {P : Int} {s l : List Job} {k i : Nat} {j : Job} {u : Request}

theorem Maximum.perm (h : Maximum s k) (p : s.Perm l) : Maximum l k := by
  obtain ⟨⟨a,m,f,rfl⟩,b⟩ := h
  obtain ⟨c,r,n⟩ := List.exists_perm_sublist m p
  refine ⟨⟨c,n,feasible_perm r.symm f,r.length_eq⟩,?_⟩
  intro z g h
  obtain ⟨q,e,w⟩ := List.exists_perm_sublist g p.symm
  rw [← e.length_eq]
  exact b q w (feasible_perm e.symm h)

theorem Active.nodup (h : Active P s) : s.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    ((List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp h.1)).imp
      (fun x e => x (congrArg Job.id e)))

theorem Active.perm (h : Active P s) (p : s.Perm l) : Active P l :=
  ⟨h.1.perm (p.map Job.id),fun _ m => h.2 _ (p.mem_iff.mpr m)⟩

theorem Active.advance (h : Active P s) (a : Allowed P s u) : Active P (u.apply s) := by
  cases u with
  | insert j =>
    refine ⟨List.nodup_cons.mpr ⟨a.1,h.1⟩,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact a.2
    · exact h.2 x m
  | erase i =>
    exact ⟨h.1.sublist (List.Sublist.map Job.id List.filter_sublist),
      fun _ m => h.2 _ (List.mem_filter.mp m).1⟩

/-- Semantic lookup and the actual handle dictionary. -/
def findJob (id : Nat) : List Job → Job
  | [] => ⟨0,0,0⟩
  | j::l => if j.id = id then j else findJob id l

def archive : List Job → Int → Cell
  | [] => fun _ => nil
  | j::l => put (archive l) j.id j.bytes

theorem known (d : (s.map Job.id).Nodup) (m : j ∈ s) :
    findJob j.id s = j ∧ archive s j.id = j.bytes := by
  induction s with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp m with rfl|m
    · simp [findJob,archive,put]
    · have e : x.id ≠ j.id := fun t => a (List.mem_map.mpr ⟨j,m,t.symm⟩)
      have c : (j.id : Int) ≠ x.id := by omega
      simp [findJob,archive,put,e,c,ih b m]

theorem Active.found (h : Active P s) (m : i ∈ s.map Job.id) :
    findJob i s ∈ s ∧ (findJob i s).id = i ∧ archive s i = (findJob i s).bytes := by
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  rw [(known h.1 mj).1]
  exact ⟨mj,rfl,(known h.1 mj).2⟩

theorem Active.unique (h : Active P s) {a b : Job} (x : a ∈ s) (y : b ∈ s)
    (eq : a.id = b.id) : a = b := by
  rw [← (known h.1 x).1,eq,(known h.1 y).1]

theorem archive_erase (i : Nat) (s : List Job) :
    put (archive s) i nil = archive ((Request.erase i).apply s) := by
  simp only [Request.apply]
  induction s with
  | nil => funext x; simp [put,archive]
  | cons j l ih =>
    funext x
    by_cases m : j.id = i
    · simp only [List.filter_cons,decide_eq_true_eq,m,ne_eq,not_true_eq_false,ite_false]
      rw [← ih]
      simp [archive,put,m]; split <;> simp_all
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left m,archive]
      rw [← ih]
      simp only [put]
      split <;> split <;> simp_all <;> omega

def Request.job (s : List Job) : Request → Job
  | .insert j => j
  | .erase id => findJob id s

def Request.add : Request → Bool
  | .insert _ => true
  | .erase _ => false

def command (P : Int) (j : Job) (add : Bool) : Edit := ⟨tag P j,add,j.l⟩
def Request.edit (P : Int) (s : List Job) (u : Request) := command P (u.job s) u.add

theorem Active.sound (h : Active P s) (a : Allowed P s u) : Sound P (u.job s) := by
  cases u with
  | insert j => exact a.2
  | erase i => exact h.2 _ (h.found a).1

theorem command_ok (v : Sound P j) (add : Bool) : (command P j add).Within P := by
  have hp : 0 < P := by have := v.1; omega
  have e := (tag_decode v.1).1
  have w := v.2
  change 0 < tag P j ∧ tag P j < P*P ∧ (j.l : Int) < tag P j/P
  rw [e]
  refine ⟨?_,?_,by omega⟩
  · have := Int.mul_pos (show 0 < (j.r : Int) by omega) hp
    unfold tag; omega
  · have := Int.mul_le_mul_of_nonneg_right (show (j.r : Int)+1 ≤ P by omega)
      (Int.le_of_lt hp)
    rw [Int.add_mul,Int.one_mul] at this
    have := v.1
    unfold tag; omega

theorem archive_change (h : Active P s) (a : Allowed P s u) :
    put (archive s) (u.job s).id (if u.add then (u.job s).bytes else nil) =
      archive (u.apply s) := by
  cases u with
  | insert j => rfl
  | erase i =>
    change put _ (findJob i s).id nil = _
    rw [(h.found a).2.1,archive_erase]

end Two
