module

public import Two.Sparse
public import Two.Count

@[expose] public section

namespace Two

open Keys Machine Cell

/-- A key packs finish and handle, with the finish more significant. -/
def tag (P : Int) (j : Job) := (j.r : Int)*P + j.id

theorem tag_decode {P : Int} {j : Job} (b : (j.id : Int) < P) :
    tag P j / P = j.r ∧ tag P j % P = j.id := by
  have hp : 0 < P := by omega
  have g : tag P j % P = j.id := by
    rw [tag,Int.add_comm,Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) b
  have z := Int.emod_add_mul_ediv (tag P j) P
  rw [g,Int.mul_comm P] at z
  change (j.id : Int) + tag P j / P * P = (j.r : Int) * P + j.id at z
  exact ⟨Int.eq_of_mul_eq_mul_right (by omega : P ≠ 0) (by omega),g⟩

/-- The value at an occupied key is a start time. -/
structure Tape where
  dom : Keys
  start : Int → Nat
  vacant : ∀ x, x ∉ dom → start x = 0

namespace Tape

def make (s : Keys) (v : Int → Nat) : Tape :=
  ⟨s,fun z => if z ∈ s then v z else 0,by simp; grind⟩

def blank := make empty (fun _ => 0)

def wave (P : Int) (t : Tape) (z : Int) : Job :=
  ⟨(z%P).toNat,t.start z,(z/P).toNat⟩

def jobs (P : Int) (t : Tape) := t.dom.down.map (t.wave P)

def bytes (t : Tape) := t.dom.table (fun z => num (t.start z))

def size (t : Tape) := t.dom.size

def restrict (t : Tape) (s : Keys) := make s t.start

def below (t : Tape) (x : Int) := t.restrict (t.dom.below x)

def above (t : Tape) (x : Int) := t.restrict (t.dom.above x)

def between (t : Tape) (a b : Int) := t.restrict (t.dom.between a b)

def Within (P : Int) (t : Tape) :=
  ∀ z ∈ t.dom, 0 < z ∧ z < P*P ∧ (t.start z : Int) < z/P

variable {P z : Int} {s : Keys} {t u : Tape}

@[ext] theorem ext (d : t.dom = u.dom) (a : ∀ z ∈ t.dom, t.start z = u.start z) : t = u := by
  have h : t.start = u.start := by
    funext z
    by_cases m : z ∈ t.dom
    · exact a _ m
    · rw [t.vacant _ m,u.vacant _ (by rwa [← d])]
  cases t; cases u; congr

@[simp] theorem restrict_dom (t : Tape) (s : Keys) : (t.restrict s).dom = s := rfl

theorem restrict_start (t : Tape) (m : z ∈ s) : (t.restrict s).start z = t.start z :=
  ite_eq_left m

theorem restrict_jobs (P : Int) (t : Tape) (s : Keys) :
    (t.restrict s).jobs P = s.down.map (t.wave P) := by
  apply List.map_congr_left
  intro z m
  simp [wave,restrict_start (s:=s) t ((mem_down ..).mp m)]

@[simp] theorem jobs_length (P : Int) (t : Tape) : (t.jobs P).length = t.size := by
  simp [jobs,size]

@[simp] theorem mem_jobs (P : Int) (t : Tape) (j : Job) :
    j ∈ t.jobs P ↔ ∃ z ∈ t.dom, t.wave P z = j := by simp [jobs]

@[simp] theorem blank_jobs (P : Int) : blank.jobs P = [] := rfl

theorem wave_tag (hp : 0 < P) (t : Tape) (a : 0 ≤ z) : tag P (t.wave P z) = z := by
  have m := Int.ediv_nonneg a (Int.le_of_lt hp)
  have e := Int.emod_nonneg z (show P ≠ 0 by omega)
  simp only [tag,wave,Int.toNat_of_nonneg m,Int.toNat_of_nonneg e]
  rw [Int.add_comm,Int.mul_comm,Int.emod_add_mul_ediv]

theorem Within.restrict (h : Within P t) (m : ∀ x ∈ s, x ∈ t.dom) :
    Within P (t.restrict s) := by
  intro z hz
  rw [restrict_start (s:=s) t hz]
  exact h _ (m _ hz)

theorem Within.part (h : Within P t) (a b : Int) : Within P (t.between a b) :=
  h.restrict (fun _ m => ((mem_between ..).mp m).1)

theorem Within.before (h : Within P t) (a : Int) : Within P (t.below a) :=
  h.restrict (fun _ m => ((mem_below ..).mp m).1)

theorem Within.after (h : Within P t) (a : Int) : Within P (t.above a) :=
  h.restrict (fun _ m => ((mem_above ..).mp m).1)

theorem Within.valid (h : Within P t) : Valid (t.jobs P) := by
  intro j m
  obtain ⟨z,u,rfl⟩ := (mem_jobs ..).mp m
  have := h z u
  simp only [wave]; omega

theorem Within.fits (hp : 0 < P) (h : Within P t) : Fits P (t.jobs P) := by
  intro j m
  obtain ⟨z,u,rfl⟩ := (mem_jobs ..).mp m
  have := Int.ediv_lt_of_lt_mul hp (h z u).2.1
  simp only [wave]; omega

theorem Within.startBound (hp : 0 < P) (h : Within P t) (z : Int) :
    (t.start z : Int) < P := by
  by_cases m : z ∈ t.dom
  · exact Int.lt_trans (h z m).2.2 (Int.ediv_lt_of_lt_mul hp (h z m).2.1)
  · rw [t.vacant z m]; exact hp

theorem Within.inside (h : Within P t) : Inside (P*P) t.dom :=
  fun z m => ⟨Int.le_of_lt (h z m).1,(h z m).2.1⟩

theorem Within.nodup (hp : 0 < P) (h : Within P t) : (t.jobs P).Nodup := by
  rw [jobs,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply t.dom.down_sorted.imp_of_mem
  intro x y a b lt eq
  have e := congrArg (tag P) eq
  rw [wave_tag hp _ (h.inside _ ((mem_down ..).mp a)).1,
    wave_tag hp _ (h.inside _ ((mem_down ..).mp b)).1] at e
  omega

theorem ordered (hp : 0 < P) (t : Tape) : Ordered (t.jobs P) := by
  rw [Ordered,jobs,List.pairwise_map]
  exact t.dom.down_sorted.imp (fun e => Int.toNat_le_toNat (Int.ediv_le_ediv hp (Int.le_of_lt e)))

theorem Within.optimal (hp : 0 < P) (h : Within P t) :
    Maximum (t.jobs P) (answer P (first P (t.jobs P) 0) (diag P (t.jobs P) 0)) :=
  action_maximum hp (t.ordered hp) h.valid (h.fits hp)

end Tape
end Two
