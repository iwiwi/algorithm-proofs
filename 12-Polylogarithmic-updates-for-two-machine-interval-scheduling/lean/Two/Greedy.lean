module

public import Two.Problem

@[expose] public section

namespace Two

/-! We write the latest finish first. Equal finishes may occur in any order. -/

def Ordered (p : List Job) : Prop := p.Pairwise fun i j => j.r ≤ i.r

def Valid (p : List Job) : Prop := ∀ j ∈ p, j.l < j.r

theorem depth_perm {p q : List Job} (h : p.Perm q) (t : Nat) :
    depth p t = depth q t := h.countP_eq _

theorem feasible_perm {p q : List Job} (h : p.Perm q) (f : Feasible p) :
    Feasible q := fun t => (depth_perm h t) ▸ f t

theorem depth_cons (j : Job) (p : List Job) (t : Nat) :
    depth (j::p) t = depth p t + if j.l ≤ t ∧ t < j.r then 1 else 0 := by
  simp [depth, List.countP_cons]

theorem sched_feasible {p : List Job} (h : Schedulable p) : Feasible p := by
  obtain ⟨a,b,hp,ha,hb⟩ := h
  intro t
  rw [depth_perm hp, depth, List.countP_append]
  exact Nat.add_le_add (ha t) (hb t)

structure Front where
  x : Nat
  y : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Use the latest of the two available machines. -/
def step (j : Job) (s : Front) : Front :=
  if s.y ≤ j.l then ⟨s.x,j.r,s.n+1⟩
  else if s.x ≤ j.l then ⟨s.y,j.r,s.n+1⟩ else s

def scan : List Job → Front
  | [] => ⟨0,0,0⟩
  | j::p => step j (scan p)

def Ready (s : Front) (b : Nat) : Prop := s.x ≤ s.y ∧ s.y ≤ b

theorem step_ready {s : Front} {j : Job} (h : Ready s j.r) :
    Ready (step j s) j.r := by
  unfold step Ready at *
  split
  · exact ⟨Nat.le_trans h.1 h.2, Nat.le_refl _⟩
  · split
    · exact ⟨h.2,Nat.le_refl _⟩
    · exact h

theorem scan_ready {p : List Job} (ho : Ordered p) {b : Nat}
    (hb : ∀ i ∈ p, i.r ≤ b) : Ready (scan p) b := by
  induction p generalizing b with
  | nil => simp [scan, Ready]
  | cons j p ih =>
    have h := List.pairwise_cons.mp ho
    have r := step_ready (j:=j) (ih h.2 h.1)
    exact ⟨r.1, Nat.le_trans r.2 (hb j (by simp))⟩

/-- Each level of the two-slot frontier has a witness in the scanned jobs. -/
def Pressure (p : List Job) (s : Front) : Prop :=
  (∀ t, t < s.y → ∃ u, t ≤ u ∧ u < s.y ∧ 1 ≤ depth p u) ∧
  (∀ t, t < s.x → ∃ u, t ≤ u ∧ u < s.y ∧ 2 ≤ depth p u)

theorem depth_ge {p : List Job} {j : Job} {t : Nat} :
    depth p t ≤ depth (j::p) t := by rw [depth_cons]; omega

theorem pressure_step {p : List Job} {j : Job} {s : Front} (hp : Pressure p s)
    (hv : j.l < j.r) (hr : Ready s j.r) : Pressure (j::p) (step j s) := by
  have top : ∀ t, t < j.r → ∃ u, t ≤ u ∧ u < j.r ∧ 1 ≤ depth (j::p) u := by
    intro t ht
    refine ⟨max t j.l, by omega, by omega, ?_⟩
    rw [depth_cons, ite_eq_left (by omega)]
    omega
  have old : ∀ t, t < s.x → ∃ u, t ≤ u ∧ u < s.y ∧ 2 ≤ depth (j::p) u := by
    intro t ht
    obtain ⟨u,h₁,h₂,h₃⟩ := hp.2 t ht
    exact ⟨u,h₁,h₂,Nat.le_trans h₃ depth_ge⟩
  have ry := hr.2
  unfold step
  split
  · refine ⟨fun t ht => top t ht, ?_⟩
    intro t ht
    obtain ⟨u,h₁,h₂,h₃⟩ := old t ht
    exact ⟨u,h₁,Nat.lt_of_lt_of_le h₂ ry,h₃⟩
  split
  · refine ⟨fun t ht => top t ht, ?_⟩
    intro t ht
    change t < s.y at ht
    have prev : ∃ u, max t j.l ≤ u ∧ u < s.y ∧ 1 ≤ depth p u := by
      have hu : max t j.l < s.y := by omega
      exact hp.1 _ hu
    obtain ⟨u,h₁,h₂,h₃⟩ := prev
    refine ⟨u,by omega,Nat.lt_of_lt_of_le h₂ ry,?_⟩
    rw [depth_cons, ite_eq_left (by omega)]
    omega
  · refine ⟨?_,old⟩
    intro t ht
    obtain ⟨u,h₁,h₂,h₃⟩ := hp.1 t ht
    exact ⟨u,h₁,h₂,Nat.le_trans h₃ depth_ge⟩

theorem scan_full {p : List Job} (ho : Ordered p) (hv : Valid p)
    (hf : Feasible p) : (scan p).n = p.length ∧ Pressure p (scan p) := by
  induction p with
  | nil => simp [scan, Pressure]
  | cons j p ih =>
    have h := List.pairwise_cons.mp ho
    have v := hv j (by simp)
    obtain ⟨hn,hp⟩ := ih h.2 (fun i hi => hv i (by simp [hi]))
      (fun t => Nat.le_trans depth_ge (hf t))
    have hr : Ready (scan p) j.r := scan_ready h.2 h.1
    have can : (scan p).x ≤ j.l := by
      apply Decidable.byContradiction
      intro hz
      obtain ⟨u,h₁,h₂,h₃⟩ := hp.2 _ (Nat.lt_of_not_le hz)
      have f := hf u
      rw [depth_cons, ite_eq_left (And.intro h₁ (Nat.lt_of_lt_of_le h₂ hr.2))] at f
      omega
    refine ⟨?_,pressure_step hp v hr⟩
    simp only [scan, step, can, ite_true, List.length_cons]
    split <;> simp [hn]

/-- One more job can compensate for one later availability. -/
def Ahead (s t : Front) : Prop :=
  t.n ≤ s.n ∧ (s.n = t.n → s.x ≤ t.x ∧ s.y ≤ t.y) ∧ (s.n = t.n + 1 → s.x ≤ t.y)

theorem ahead_skip {j : Job} {s t : Front} (h : Ahead s t) (ht : t.x ≤ t.y) :
    Ahead (step j s) t := by
  unfold step Ahead at *
  split
  · dsimp only
    omega
  · split
    · dsimp only
      omega
    · exact h

theorem ahead_step {j : Job} {s t : Front} (h : Ahead s t) (hs : Ready s j.r)
    (ht : Ready t j.r) : Ahead (step j s) (step j t) := by
  by_cases ha : t.x ≤ j.l
  · unfold Ahead Ready step at *
    simp only [ha, ite_true]
    split <;> split
    all_goals first | (split <;> dsimp only <;> omega) | (dsimp only; omega)
  · have no : ¬ t.y ≤ j.l := fun x => ha (Nat.le_trans ht.1 x)
    rw [show step j t = t by simp [step, no, ha]]
    exact ahead_skip h ht.1

theorem ahead_sub {p q : List Job} (hs : q.Sublist p) (ho : Ordered p) :
    Ahead (scan p) (scan q) := by
  induction hs with
  | slnil => simp [Ahead,scan]
  | cons j sub ih =>
    have o := List.pairwise_cons.mp ho
    exact ahead_skip (ih o.2)
      (scan_ready (o.2.sublist sub) (b:=j.r) (fun i hi => o.1 i (sub.subset hi))).1
  | cons_cons j sub ih =>
    have o := List.pairwise_cons.mp ho
    exact ahead_step (ih o.2) (scan_ready o.2 o.1)
      (scan_ready (o.2.sublist sub) (b:=j.r) (fun i hi => o.1 i (sub.subset hi)))

def Lane (p : List Job) (b : Nat) : Prop :=
  (∀ t, depth p t ≤ 1) ∧ ∀ t, b ≤ t → depth p t = 0

theorem Lane.add {p : List Job} {j : Job} {b : Nat}
    (h : Lane p b) (hb : b ≤ j.l) (hv : j.l < j.r) : Lane (j::p) j.r := by
  constructor
  · intro t
    rw [depth_cons]
    split
    · rw [h.2 t (by omega)]
      decide
    · have := h.1 t
      omega
  · intro t ht
    rw [depth_cons, h.2 t (by omega), ite_eq_right (by omega)]

theorem chosen {p : List Job} (hv : Valid p) :
    ∃ s a b : List Job, s.Sublist p ∧ s.Perm (a ++ b) ∧ s.length = (scan p).n ∧
      Lane a (scan p).x ∧ Lane b (scan p).y := by
  induction p with
  | nil => exact ⟨[],[],[],by simp,by simp,rfl,by simp [Lane,depth],by simp [Lane,depth]⟩
  | cons j p ih =>
    obtain ⟨s,a,b,hs,hp,hn,ha,hb⟩ := ih (fun i hi => hv i (by simp [hi]))
    have v := hv j (by simp)
    rw [scan,step]
    split
    next h =>
      refine ⟨j::s,a,j::b,hs.cons_cons _,?_,congrArg Nat.succ hn,ha,hb.add h v⟩
      exact (hp.cons j).trans List.perm_middle.symm
    split
    next h =>
      refine ⟨j::s,b,j::a,hs.cons_cons _,?_,congrArg Nat.succ hn,hb,ha.add h v⟩
      exact ((hp.trans List.perm_append_comm).cons j).trans List.perm_middle.symm
    · exact ⟨s,a,b,hs.cons _,hp,hn,ha,hb⟩

theorem greedy_maximum {p : List Job} (ho : Ordered p) (hv : Valid p) :
    Maximum p (scan p).n := by
  obtain ⟨s,a,b,hs,hp,hn,ha,hb⟩ := chosen hv
  refine ⟨⟨s,hs,sched_feasible ⟨a,b,hp,ha.1,hb.1⟩,hn⟩,?_⟩
  intro q sub hf
  have eq := (scan_full (List.Pairwise.sublist sub ho)
    (fun i hi => hv i (sub.subset hi)) hf).1
  exact eq ▸ (ahead_sub sub ho).1

theorem schedule_iff (p : List Job) (hv : Valid p) : Feasible p ↔ Schedulable p := by
  refine ⟨?_,sched_feasible⟩
  intro hf
  let le := fun i j : Job => decide (j.r ≤ i.r)
  let q := p.mergeSort le
  have hp : q.Perm p := List.mergeSort_perm p le
  have ho : Ordered q := by
    have h := List.pairwise_mergeSort (le:=le)
      (by simp [le]; intros; omega) (by simp [le]; intros; omega) p
    simpa [Ordered,le,q] using h
  have v : Valid q := fun i hi => hv i (hp.mem_iff.mp hi)
  have hn := (scan_full ho v (feasible_perm hp.symm hf)).1
  obtain ⟨s,a,b,hs,he,hl,ha,hb⟩ := chosen v
  have eq : s = q := hs.eq_of_length (hl.trans hn)
  subst s
  exact ⟨a,b,hp.symm.trans he,ha.1,hb.1⟩

end Two
