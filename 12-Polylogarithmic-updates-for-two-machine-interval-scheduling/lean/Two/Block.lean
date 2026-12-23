module
public import Two.Count

@[expose] public section
namespace Two.Block

/-!
A static summary consists of the first and diagonal maps. Lists of jobs
in the development run from right to left. Thus the product of an
earlier block s and a later block t is represented by t ++ s.
-/

variable {P : Int} {s t : List Job}

/-- Reconstruct the untruncated second action with two scalar pairs. -/
def combine (P : Int) (a b : Int × Int) :=
  (a.1, if a.1%P = b.1%P then min (a.2 + (b.1-a.1)) b.2 else b.1)

def values (P : Int) (s : List Job) (x : Int) := (first P s x,diag P s x)

theorem combine_eq (h : 0 < P) (v : Valid t) (p q : Int) :
    combine P (values P t p) (values P t q) = (first P t p,second P t p q) := by
  unfold combine values
  refine Prod.ext rfl ?_
  dsimp only
  split
  next e =>
    rw [periodic_meet h v e]
    have d := diag_shift h v p _ (div_diff.mpr e.symm)
    rw [←d]
    rcases Int.le_total (p + (first P t q - first P t p)) q with a | a
    · rw [Int.min_eq_left a,Int.min_eq_left ((diag_lift h v).mono a)]
    · rw [Int.min_eq_right a,Int.min_eq_right ((diag_lift h v).mono a)]
  next e => exact (separate h v e).symm

theorem product (h : 0 < P) (v : Valid t) (s : List Job) (x : Int) :
    combine P (values P t (first P s x)) (values P t (diag P s x)) =
      values P (t ++ s) x := by
  rw [combine_eq h v,values,first_cat]
  unfold diag
  rw [second_cat]

/-- A periodic map collapsing an interval of residues to any point in it. -/
structure Gap (P : Int) where
  lo : Int
  hi : Int
  z : Int
  low : 0 ≤ lo
  left : lo ≤ z
  right : z ≤ hi
  high : hi < P

namespace Gap

variable (g : Gap P)

def move (x : Int) :=
  if g.lo ≤ x % P ∧ x % P ≤ g.hi then x - x % P + g.z else x

def avoids (s : List Job) :=
  ∀ j ∈ s, (j.l < g.lo ∨ g.hi < j.l) ∧ (j.r < g.lo ∨ g.hi < j.r)

theorem pos (g : Gap P) : 0 < P := by
  have := g.low
  have := g.left
  have := g.right
  have := g.high
  omega

theorem shift (x d : Int) (u : P ∣ d) : g.move (x+d) = g.move x + d := by
  rw [move,shift_mod x u,move]
  split <;> omega

theorem mono {x y : Int} (v : x ≤ y) : g.move x ≤ g.move y := by
  have a := Int.emod_lt_of_pos x g.pos
  have b := Int.emod_lt_of_pos y g.pos
  have c := Int.emod_nonneg x (Int.ne_of_gt g.pos)
  have d := Int.emod_nonneg y (Int.ne_of_gt g.pos)
  have ha : P ∣ x-x%P := div_diff.mpr (Int.emod_emod ..).symm
  have hb : P ∣ y-y%P := div_diff.mpr (Int.emod_emod ..).symm
  have u : x-x%P = y-y%P ∨ x-x%P+P ≤ y-y%P := by
    rcases Int.lt_trichotomy (x-x%P) (y-y%P) with l|l|l
    · have := Int.le_of_dvd (by omega) (Int.dvd_sub hb ha)
      omega
    · exact .inl l
    · have := Int.le_of_dvd (by omega) (Int.dvd_sub ha hb)
      omega
  have := g.low
  have := g.high
  have := g.left
  have := g.right
  unfold move
  split <;> split <;> omega

theorem lower (x y : Int) : g.move (min x y) = min (g.move x) (g.move y) := by
  rcases Int.le_total x y with a|a
  · rw [Int.min_eq_left a,Int.min_eq_left (g.mono a)]
  · rw [Int.min_eq_right a,Int.min_eq_right (g.mono a)]

theorem upper (x y : Int) : g.move (max x y) = max (g.move x) (g.move y) := by
  rcases Int.le_total x y with a|a
  · rw [Int.max_eq_right a,Int.max_eq_right (g.mono a)]
  · rw [Int.max_eq_left a,Int.max_eq_left (g.mono a)]

theorem fixed {x : Int} (v : 0 ≤ x) (u : x < P) (e : x < g.lo ∨ g.hi < x) :
    g.move x = x := by
  rw [move,Int.emod_eq_of_lt v u,ite_eq_right (by omega)]

theorem turn_ok {b : Int} (w : 0 ≤ b) (u : b < P) (v : b < g.lo ∨ g.hi < b)
    (x : Int) : turn P b (g.move x) = g.move (turn P b x) := by
  by_cases e : g.lo ≤ x%P ∧ x%P ≤ g.hi
  · have a := g.low
    have c := g.left
    have d := g.right
    have f := g.high
    have h : g.move x % P = g.z % P := by
      rw [move,ite_eq_left e,Int.add_comm,shift_mod _ (div_diff.mpr (Int.emod_emod ..).symm)]
    rw [turn_same b h,turn_same b (Int.emod_emod x P).symm]
    rcases v with l|l
    · have k : turn P b g.z = g.z-P := by
        rw [turn_same b (Int.sub_emod_right g.z P).symm,turn_eq (by omega) (by omega)]
      rw [k,turn_same b (Int.sub_emod_right (x%P) P).symm,
        turn_eq (by omega) (by omega),move,Int.sub_emod_right,Int.emod_emod,
        ite_eq_left e]
      omega
    · rw [turn_eq (by omega) (by omega),turn_eq (by omega) (by omega),
        move,Int.emod_emod,ite_eq_left e]
      omega
  · rw [move,ite_eq_right e,move,turn_mod,ite_eq_right e]

theorem offset {b : Int} (w : 0 ≤ b) (u : b < P) (v : b < g.lo ∨ g.hi < b)
    (x : Int) : off P b (g.move x) = off P b x := by
  rw [off,g.turn_ok w u v,off,move,move,turn_mod]
  split <;> omega

theorem gate_ok {b : Int} (w : 0 ≤ b) (u : b < P) (v : b < g.lo ∨ g.hi < b)
    (a x : Int) : gate P (g.move a) b (g.move x) = g.move (gate P a b x) := by
  rw [gate,gate,g.shift _ _ (off_dvd ..),g.lower,g.turn_ok w u v,g.offset w u v]

theorem commute (w : Valid s) (f : Fits P s) (e : g.avoids s) (p x : Int) :
    first P s (g.move p) = g.move (first P s p) ∧
    second P s (g.move p) (g.move x) = g.move (second P s p x) := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j s ih =>
    have v := valid_cons w
    have r := f j List.mem_cons_self
    have a : (0:Int) ≤ j.l := by omega
    have b : (j.l:Int) < P := by have := v.1; omega
    obtain ⟨l,t⟩ := e j List.mem_cons_self
    have m : g.move (j.r-P) = j.r-P := by
      rw [Int.sub_eq_add_neg,g.shift _ _ (Int.dvd_neg.mpr (Int.dvd_refl P)),
        g.fixed (by omega) r t]
    obtain ⟨u,d⟩ := ih v.2 (fun k h => f k (List.mem_cons_of_mem _ h))
      (fun k h => e k (List.mem_cons_of_mem _ h))
    simp only [first,second,Job.single,Job.second,spare,u,d,g.turn_ok a b l]
    constructor
    · rw [←g.gate_ok a b l,m]
    · rw [←g.gate_ok a b l,g.upper,m]

end Gap

/-- Sample locations for a static block. An endpoint and the following
integer are both included so every endpoint is a singleton cell. -/
def cuts (s : List Job) := (0:Int) :: s.flatMap fun j => [↑j.l,↑j.l+1,↑j.r,↑j.r+1]

theorem cuts_length (s : List Job) : (cuts s).length = 4*s.length+1 := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    simp only [cuts,List.flatMap_cons,List.length_cons,List.length_append,List.length_nil] at *
    omega

theorem cut_members {j : Job} (h : j ∈ s) :
    (j.l : Int) ∈ cuts s ∧ (j.l : Int)+1 ∈ cuts s ∧
      (j.r : Int) ∈ cuts s ∧ (j.r : Int)+1 ∈ cuts s := by
  unfold cuts
  refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,h,?_⟩),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,h,?_⟩),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,h,?_⟩),
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,h,?_⟩)⟩ <;> simp

/-- Recover a value from the preceding cut at u by interpolation.
The slope is one exactly when the output has the original residue,
with either interpretation giving the same value at a singleton. -/
def extend (P u x y : Int) := if y%P = u then y+(x-u) else y

theorem piece (w : Valid s) (f : Fits P s) {u x : Int} (lo : 0 ≤ u)
    (le : u ≤ x) (hi : x < P) (last : ∀ c ∈ cuts s, c ≤ x → c ≤ u) :
    extend P u x (first P s u) = first P s x ∧
    extend P u x (diag P s u) = diag P s x := by
  by_cases a : x=u
  · subst x
    simp [extend]
  let g := fun z (p : u≤z) (q : z≤x) => Gap.mk (P:=P) u x z lo p q hi
  have comm : ∀ z, u ≤ z → z ≤ x → extend P u z (first P s u) = first P s z ∧
      extend P u z (diag P s u) = diag P s z := by
    intro z p q
    have e : (g z p q).avoids s := by
      intro j k
      obtain ⟨i,b,c,d⟩ := cut_members k
      have := last _ i
      have := last _ b
      have := last _ c
      have := last _ d
      dsimp [g]
      omega
    have r : (g z p q).move u = z := by
      simp only [Gap.move,Int.emod_eq_of_lt lo (show u<P by omega),g]
      split <;> omega
    obtain ⟨t,v⟩ := (g z p q).commute w f e u u
    rw [r] at t v
    have keep : (g u (Int.le_refl _) le).avoids s := e
    obtain ⟨b,d⟩ := (g u (Int.le_refl _) le).commute w f keep u u
    have start : (g u (Int.le_refl _) le).move u = u := by
      simp only [Gap.move,Int.emod_eq_of_lt lo (show u<P by omega),g]
      split <;> omega
    rw [start] at b d
    have step : ∀ y, y = (g u (Int.le_refl _) le).move y →
        extend P u z y = (g z p q).move y := by
      intro y h
      simp only [Gap.move,g,extend] at *
      split <;> split <;> omega
    exact ⟨(step _ b).trans t.symm,(step _ d).trans v.symm⟩
  exact comm x le (Int.le_refl _)

structure Row where
  pos : Int
  data : Int × Int

def sample (P : Int) (s : List Job) (z : Int) : Row := ⟨z,values P s z⟩
def table (P : Int) (s : List Job) := (cuts s).map (sample P s)

theorem table_length (P : Int) (s : List Job) : (table P s).length = 4*s.length+1 := by
  rw [table,List.length_map,cuts_length]

/-- A direct scan suffices to define the lookup independently of any
choice of a search structure. The input order of the rows is arbitrary
after the initial sample at zero. -/
def pick (x : Int) (b : Row) : List Row → Row
  | [] => b
  | a :: l => pick x (if b.pos ≤ a.pos ∧ a.pos ≤ x then a else b) l

theorem pick_spec (P x : Int) (s : List Job) (l : List Int) (u : Int) (e : u ≤ x) :
    ∃ z, pick x (sample P s u) (l.map (sample P s)) = sample P s z ∧
      u ≤ z ∧ z ≤ x ∧ ∀ i ∈ l, i ≤ x → i ≤ z := by
  induction l generalizing u with
  | nil => exact ⟨u,rfl,Int.le_refl _,e,by simp⟩
  | cons i l ih =>
    rw [List.map_cons,pick]
    split
    next h =>
      change u ≤ i ∧ i ≤ x at h
      obtain ⟨z,p,q,r,b⟩ := ih i h.2
      exact ⟨z,p,Int.le_trans h.1 q,r,by simp [q]; exact b⟩
    next h =>
      change ¬(u ≤ i ∧ i ≤ x) at h
      obtain ⟨z,p,q,r,b⟩ := ih u e
      refine ⟨z,p,q,r,?_⟩
      intro j m l
      rcases List.mem_cons.mp m with rfl|k
      · omega
      · exact b j k l

def read (P : Int) (l : List Row) (x : Int) : Int × Int :=
  match l with
  | [] => (x,x)
  | b::t =>
    let r := x%P
    let d := x-r
    let a := pick r b t
    (extend P a.pos r a.data.1 + d,extend P a.pos r a.data.2 + d)

theorem read_eq (h : 0 < P) (w : Valid s) (f : Fits P s) (x : Int) :
    read P (table P s) x = values P s x := by
  have a := Int.emod_nonneg x (by omega : P ≠ 0)
  obtain ⟨z,k,u,v,b⟩ := pick_spec P (x%P) s (cuts s).tail 0 a
  have last : ∀ i ∈ cuts s, i ≤ x%P → i ≤ z := by
    intro i m p
    rcases List.mem_cons.mp m with rfl|r
    · exact u
    exact b _ r p
  obtain ⟨y,r⟩ := piece w f u v (Int.emod_lt_of_pos x h) last
  change (extend P (pick _ _ _).pos _ (pick _ _ _).data.1 + (x-x%P),_) = _
  simp only [cuts,List.tail_cons] at k
  rw [k]
  change (extend P z (x%P) (first P s z) + (x-x%P),
    extend P z (x%P) (diag P s z) + (x-x%P)) = _
  rw [y,r,values]
  exact Prod.ext (unfold_input (first_lift h w) x).symm
    (unfold_input (diag_lift h w) x).symm

/-- Use just the table to act on any two lifted availabilities. -/
def act (P : Int) (l : List Row) (p x : Int) :=
  combine P (read P l p) (read P l x)

theorem act_eq (h : 0 < P) (w : Valid s) (f : Fits P s) (p x : Int) :
    act P (table P s) p x = (first P s p,second P s p x) := by
  rw [act,read_eq h w f,read_eq h w f,combine_eq h w]

/-- Join two summaries, keeping one zero entry and the four cuts per job.
The direct definition evaluates each sample by linear scans. -/
def join (P : Int) (l r : List Row) :=
  (r ++ l.tail).map fun a =>
    let v := read P l a.pos
    Row.mk a.pos (act P r v.1 v.2)

theorem join_eq (h : 0 < P) (w : Valid s) (v : Valid t) (f : Fits P s) (g : Fits P t) :
    join P (table P s) (table P t) = table P (t++s) := by
  let e := fun a : Row => Row.mk a.pos (values P (t++s) a.pos)
  have m : join P (table P s) (table P t) =
      (table P t ++ (table P s).tail).map e := by
    apply List.map_congr_left
    intro a _
    dsimp only [e,act]
    rw [read_eq h w f,read_eq h v g,read_eq h v g]
    exact congrArg (Row.mk a.pos) (product h v s a.pos)
  rw [m]
  simp only [table,cuts,List.flatMap_append,List.map_cons,List.tail_cons,
    List.cons_append,List.map_append,List.map_map,Function.comp_def,e,sample]
  rfl

theorem ready_fold (o : Ordered s) (a : Front) (r : ∀ j ∈ s, Ready a j.r)
    {b : Nat} (z : Ready a b) (u : ∀ j ∈ s, j.r ≤ b) : Ready (s.foldr step a) b := by
  induction s generalizing b with
  | nil => exact z
  | cons i l ih =>
    obtain ⟨k,e⟩ := List.pairwise_cons.mp o
    have m := step_ready (j:=i) (ih e (fun j w => r j (List.mem_cons_of_mem _ w))
      (r i List.mem_cons_self) k)
    exact ⟨m.1,Nat.le_trans m.2 (u i List.mem_cons_self)⟩

/-- Starting at any compatible pair, the summary agrees with a direct
scan, including the objective offset in the two quotients. -/
theorem resume (h : 0 < P) (o : Ordered s) (v : Valid s) (f : Fits P s)
    {p q : Int} {a : Front} (m : Matches P p q a) (r : ∀ j ∈ s, Ready a j.r) :
    let y := act P (table P s) p q
    Matches P y.1 y.2 (s.foldr step a) ∧ answer P y.1 y.2 = (s.foldr step a).n := by
  rw [act_eq h v f]
  suffices u : Matches P (first P s p) (second P s p q) (s.foldr step a) from
    ⟨u,matches_count h u⟩
  induction s with
  | nil => exact m
  | cons j t ih =>
    obtain ⟨ord,l⟩ := List.pairwise_cons.mp o
    obtain ⟨w,k⟩ := valid_cons v
    have g := ih l k (fun i e => f i (List.mem_cons_of_mem _ e))
      (fun i e => r i (List.mem_cons_of_mem _ e))
    have ok := ready_fold l a (fun i e => r i (List.mem_cons_of_mem _ e))
      (r j List.mem_cons_self) ord
    exact matches_step w (f j List.mem_cons_self) ok g

theorem maximum (h : 0 < P) (o : Ordered s) (v : Valid s) (f : Fits P s) :
    let y := act P (table P s) 0 0
    Maximum s (answer P y.1 y.2) := by
  rw [act_eq h v f]
  exact action_maximum h o v f

end Two.Block
