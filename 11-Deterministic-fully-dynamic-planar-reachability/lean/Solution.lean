module
public import Reach.Problem

@[expose] public section

/-!
Specification of exact online reachability on a uniform word RAM.
Only the instruction and operation alphabets are shared with the library.
-/
namespace ContractAudit
open Reach.Model (Ins BOp)

/-- Arcs on labels below `n`. Input order is arbitrary and loops are permitted. -/
abbrev Edges (n : Nat) := List (Fin n × Fin n)

/-- The three commands set an arc, clear an arc, or ask a directed reachability question. -/
inductive Action | add | remove | ask
  deriving DecidableEq

/-- A command on one ordered pair. The endpoints may coincide. -/
structure Request (n : Nat) where
  how : Action
  x : Fin n
  y : Fin n

variable {n : Nat}

/-- Set or clear the specified ordered pair, even if its bit is already correct.
A query leaves the arc list unchanged. -/
def applyRequest (E : Edges n) (q : Request n) : Edges n :=
  let rest := E.filter fun a => decide (a ≠ (q.x, q.y))
  match q.how with
  | .add => (q.x, q.y) :: rest
  | .remove => rest
  | .ask => E

/-- From the current vertex, visit exactly the listed successive vertices by
directed edges and finish at `dest`. The list may be empty. -/
def follows {V : Type} (edge : V → V → Prop) (dest : V) : V → List V → Prop
  | v, [] => v = dest
  | v, u :: us => edge v u ∧ follows edge dest u us

/-- Existence of a finite directed walk, allowing length zero and repeated vertices. -/
def walk {V : Type} (edge : V → V → Prop) (v dest : V) :=
  ∃ us, follows edge dest v us

/-- Adjacency in the simple undirected support, omitting loops and ignoring direction. -/
def joined (E : Edges n) (x y : Fin n) :=
  x ≠ y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E)

/-- A minor model for the pattern `link` on `k` labels. The branch sets are
nonempty, pairwise disjoint and connected, with every required adjacency. -/
def contains (E : Edges n) (k : Nat) (link : Fin k → Fin k → Prop) : Prop :=
  ∃ X : Fin k → Fin n → Prop,
    (∀ i, ∃ x, X i x) ∧
    (∀ i j, i ≠ j → ∀ x, X i x → ¬X j x) ∧
    (∀ i x y, X i x → X i y →
      walk (fun a b => X i a ∧ X i b ∧ joined E a b) x y) ∧
    ∀ i j, link i j → ∃ x y, X i x ∧ X j y ∧ joined E x y

/-- The support contains neither the five-clique nor the complete bipartite graph with parts of size three as a minor. -/
def planar (E : Edges n) :=
  ¬contains E 5 (fun i j => i ≠ j) ∧
  ¬contains E 6 (fun i j => (i.val < 3 ∧ j.val ≥ 3) ∨ (j.val < 3 ∧ i.val ≥ 3))

/-- Every command preserves planarity. There is no requirement on how successive
embeddings are related. The theorem checks initial planarity separately. -/
def legal : Edges n → List (Request n) → Prop
  | _, [] => True
  | E, q :: qs => planar (applyRequest E q) ∧ legal (applyRequest E q) qs

/-- A memory image indexed by natural numbers. The accessible part is an initial segment. -/
abbrev Memory := Nat → Nat

/-- Cells hold unsigned `w`-bit words and the memory vanishes outside the first `s` cells. -/
def fits (w s : Nat) (m : Memory) :=
  (∀ i, m i < 2^w) ∧ ∀ i, i ≥ s → m i = 0

/-- Write a word at one address, leaving every other cell unchanged. -/
def change (m : Memory) (i v : Nat) : Memory := fun j => if j = i then v else m j

/-- Three zero cells, the vertex and arc counts, then consecutive ordered
pairs in input order. Every remaining cell initially holds zero. -/
def initWords (E : Edges n) : Memory :=
  let r := [0,0,0,n,E.length] ++ E.flatMap fun (x,y) => [x.val,y.val]
  fun j => r[j]?.getD 0

/-- Place the opcode and two labels in cells zero through two for the next call. -/
def supply (m : Memory) (q : Request n) : Memory :=
  let a := match q.how with | .add => 1 | .remove => 2 | .ask => 3
  change (change (change m 0 a) 1 q.x.val) 2 q.y.val

/-- Reduce the result modulo two to the word width. Division by zero returns
zero and remainder by zero returns the dividend, as for natural numbers in Lean. -/
def calculate (w : Nat) (x y : Nat) (op : BOp) :=
  (match op with
   | .plus => x+y
   | .minus => x+2^w-y
   | .times => x*y
   | .div => x/y
   | .mod => x%y
   | .band => x &&& y
   | .bor => x ||| y
   | .bxor => x ^^^ y) % 2^w

/-- Stop on a violated address bound or exhausted instruction budget.
The only successful result is an actual halt with its instruction count.
The budget is the auditor's recursion counter and is never a RAM operand. -/
def run (p : List Ins) (w s : Nat) : Nat → Nat → Memory → Option (Nat × Memory)
  | 0, _, _ => none
  | f+1, pc, m =>
    let resume := fun j a => (run p w s f j a).map (fun z => (z.1+1,z.2))
    match p[pc]? with
    | none => none
    | some .halt => some (1,m)
    | some (.const d v) =>
      if d < s then resume (pc+1) (change m d (v % 2^w)) else none
    | some (.read d a) =>
      if d < s ∧ a < s ∧ m a < s then resume (pc+1) (change m d (m (m a))) else none
    | some (.write a b) =>
      if a < s ∧ b < s ∧ m a < s then resume (pc+1) (change m (m a) (m b)) else none
    | some (.calc op d a b) =>
      if d < s ∧ a < s ∧ b < s then
        resume (pc+1) (change m d (calculate w (m a) (m b) op))
      else none
    | some (.le a b y z) =>
      if a < s ∧ b < s then resume (if m a ≤ m b then y else z) m else none

/-- The auditor saves only unused edit budget. A query has an independent
limit and leaves the saved amount unchanged. All calls include four transfers. -/
def succeeds (p : List Ins) (w s T : Nat) :
    Edges n → Memory → Nat → List (Request n) → Prop
  | _, _, _, [] => True
  | E, m, left, q :: qs =>
    let limit := if q.how = .ask then T else left + T
    match run p w s limit 0 (supply m q) with
    | none => False
    | some (t,h) =>
      t+4 ≤ limit ∧ fits w s h ∧
      (q.how = .ask →
        let yes := walk (fun x y => (x,y) ∈ E) q.x q.y
        (h 0 = 1 ∧ yes) ∨ (h 0 = 0 ∧ ¬yes)) ∧
      succeeds p w s T (applyRequest E q) h
        (if q.how = .ask then left else limit-(t+4)) qs

/-- Two finite programs and the constants `C` and `d` are fixed before the size `n`.
The word width is `C` times the bit length of `n+2`. For that size, the space
bound `s` and the time bound `T` are independent of the graph and the history.
Initialization includes the input words. The space bound covers all addresses
used, including temporary allocations. Only powers of the bit length are hidden
in the near-linear bounds and in the five-eighths time exponent.

For each legal finite history, queries must answer exactly in at most `T` steps
each, and every prefix with `u` edits spends at most `u * T` on edits. This includes
adaptive histories and permits an expensive reset on one edit. -/
def Statement : Prop :=
  ∃ (start next : List Ins) (C d : Nat), 0 < C ∧
    ∀ n, let log := (n+2).log2 + 1
         let w := C*log
         let K := C*log^d
         ∃ s T, 5+n ≤ s ∧ s ≤ 2^w ∧ s ≤ K*(n+2) ∧ T^8 ≤ K^8*(n+2)^5 ∧
           ∀ E : Edges n, E.Nodup → planar E →
             5+2*E.length ≤ s ∧ fits w s (initWords E) ∧
             match run start w s (K*(n+2)) 0 (initWords E) with
             | none => False
             | some (t,m) =>
               t+5+2*E.length ≤ K*(n+2) ∧ fits w s m ∧
               ∀ qs, legal E qs → succeeds next w s T E m 0 qs

/-! Connection to the main proof. -/

open Reach
variable {V : Type} {R : V → V → Prop} {v u : V} {k : Nat} {E : Edges n}
  {F : Fin k → Fin k → Prop} {m h : Memory} {p : List Ins} {i w s T t fuel : Nat}

theorem walk_iff : walk R v u ↔ Path R v u := by
  constructor
  · rintro ⟨l,f⟩
    induction l generalizing v with
    | nil => exact (show v = u from f) ▸ Path.nil
    | cons a l ih => exact (Path.edge f.1).trans (ih f.2)
  intro z
  induction z with
  | nil => exact ⟨[],rfl⟩
  | @step a b old e ih =>
    clear old
    obtain ⟨l,f⟩ := ih
    refine ⟨l ++ [b],?_⟩
    induction l generalizing v with
    | nil =>
      simp only [follows] at f
      subst v
      exact ⟨e,rfl⟩
    | cons _ _ k => exact ⟨f.1,k f.2⟩

theorem contains_iff (simple : ∀ i j, F i j → i ≠ j) :
    contains E k F ↔ Model.minor F (Model.inputGraph E) := by
  constructor
  · rintro ⟨X,ne,sep,conn,e⟩
    refine ⟨X,fun i => ⟨ne i,fun a b u v => ?_⟩,fun i j x f g => ?_,fun i j l => ?_⟩
    · apply (walk_iff.mp (conn i a b u v)).expand
      exact fun _ _ h => .edge ⟨h.1,h.2.1,h.2.2.2⟩
    · exact Classical.byContradiction (fun t => sep i j t x f g)
    obtain ⟨x,y,r,s,_,t⟩ := e i j l
    exact ⟨x,y,r,s,t⟩
  rintro ⟨X,b,d,j⟩
  refine ⟨X,fun i => (b i).1,fun i l u x g h => u (d i l x g h),
    fun i x y f g => ?_,fun i l e => ?_⟩
  · apply walk_iff.mpr
    apply ((b i).2 _ _ f g).expand
    intro a r h
    by_cases z : a = r
    · exact z ▸ Path.nil
    exact .edge ⟨h.1,h.2.1,z,h.2.2⟩
  obtain ⟨x,y,f,g,e'⟩ := j i l e
  exact ⟨x,y,f,g,fun u => simple _ _ e (d _ _ _ f (u.symm ▸ g)),e'⟩

theorem planar_iff : planar E ↔ Model.planar (Model.inputGraph E) := by
  unfold planar Model.planar
  exact and_congr (not_congr (contains_iff (fun _ _ h => h)))
    (not_congr (contains_iff (fun _ _ h => by omega)))

def translate (q : Request n) : Model.Op n :=
  ⟨match q.how with | .add => .insert | .remove => .delete | .ask => .ask, q.x, q.y⟩

theorem asks (q : Request n) : (translate q).kind = .ask ↔ q.how = .ask := by
  cases q with | mk a x y => cases a <;> simp [translate]

theorem supplied (m : Memory) (q : Request n) :
    supply m q = Model.command m (translate q) := by
  cases q with | mk a x y => cases a <;> rfl

theorem applied (E : Edges n) (q : Request n) :
    Model.inputGraph (applyRequest E q) = Model.after (Model.inputGraph E) (translate q) := by
  funext x y
  apply propext
  cases q with
  | mk a u v =>
    cases a <;> simp [Model.inputGraph,Model.after,applyRequest,translate] <;> grind

theorem bit (q : Request n) (a : Model.answer (Model.inputGraph E) (translate q) i)
    (b : q.how = .ask) :
    let yes := walk (fun x y => (x,y) ∈ E) q.x q.y
    (i = 1 ∧ yes) ∨ (i = 0 ∧ ¬yes) := by
  obtain ⟨u,v⟩ := a ((asks q).mpr b)
  dsimp only
  rw [walk_iff]
  change (i = 1 ∧ Path (Model.inputGraph E) (translate q).a (translate q).b) ∨
      (i = 0 ∧ ¬Path (Model.inputGraph E) (translate q).a (translate q).b)
  rw [←v]
  omega


theorem sized (a : Model.InSpace w s m) : fits w s m := ⟨a.words,a.empty⟩

theorem run_exact (a : Model.Run p w s i m t h) (b : t ≤ fuel) :
    run p w s fuel i m = some (t,h) := by
  induction a generalizing fuel with
  | done e =>
    cases fuel with
    | zero => omega
    | succ f => rw [run,e]
  | const e g _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [run,e,g,ite_true]
      exact congrArg (Option.map fun z : Nat × Memory => (z.1+1,z.2))
        (ih (fuel:=f) (by omega))
  | read e d v y _ ih | write e d v y _ ih | «calc» e d v y _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [run,e,d,v,y,and_self,ite_true]
      exact congrArg (Option.map fun z : Nat × Memory => (z.1+1,z.2))
        (ih (fuel:=f) (by omega))
  | test e d v _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [run,e,d,v,and_self,ite_true]
      exact congrArg (Option.map fun z : Nat × Memory => (z.1+1,z.2))
        (ih (fuel:=f) (by omega))


/-- A universal continuation property with a remaining budget for edits.
It is derived below from all prefixes of the public result. -/
def Budget (p : List Ins) (w s T : Nat) (G : Model.Graph n) (m : Memory) (left : Nat) :=
  ∀ l, Model.admissible G l → ∃ r,
    Model.execute p w s m l r ∧ Model.accurate w s T G l r ∧
    Model.writingTime l r ≤ left + T*Model.writes l

def spendable (T left : Nat) (q : Request n) :=
  if q.how = .ask then T else left + T

def remain (T left : Nat) (q : Request n) (t : Nat) :=
  if q.how = .ask then left else spendable T left q - (t+4)

variable {left : Nat} {q : Request n}

theorem first (b : Budget p w s T (Model.inputGraph E) m left)
    (v : planar (applyRequest E q)) :
    ∃ t h, Model.Run p w s 0 (Model.command m (translate q)) t h ∧
      t+4 ≤ spendable T left q ∧ Model.InSpace w s h ∧
      Model.answer (Model.inputGraph E) (translate q) (h 0) := by
  have z := planar_iff.mp v
  rw [applied] at z
  obtain ⟨r,u,a,k⟩ := b [translate q] ⟨z,trivial⟩
  cases r with
  | nil => exact False.elim u
  | cons x r =>
    obtain ⟨t,h⟩ := x
    rw [Model.execute] at u
    rw [Model.accurate] at a
    refine ⟨t,h,u.1,?_,a.1,a.2.1⟩
    by_cases ask : q.how = .ask
    · rw [spendable,ite_eq_left ask]
      exact a.2.2.1 ((asks q).mpr ask)
    simpa [Model.writingTime,Model.writes,asks,ask,spendable] using k

theorem rest (b : Budget p w s T (Model.inputGraph E) m left)
    (v : planar (applyRequest E q))
    (e : Model.Run p w s 0 (Model.command m (translate q)) t h) :
    Budget p w s T (Model.inputGraph (applyRequest E q)) h (remain T left q t) := by
  have z := planar_iff.mp v
  rw [applied] at z ⊢
  intro l a
  obtain ⟨r,u,f,k⟩ := b (translate q::l) ⟨z,a⟩
  cases r with
  | nil => exact False.elim u
  | cons x r =>
    obtain ⟨t',h'⟩ := x
    rw [Model.execute] at u
    rw [Model.accurate] at f
    obtain ⟨rfl,rfl⟩ := e.unique u.1
    refine ⟨r,u.2,f.2.2.2,?_⟩
    by_cases ask : q.how = .ask
    · simpa [Model.writingTime,Model.writes,asks,ask,remain] using k
    simp only [Model.writingTime,Model.writes,asks,ask,ite_false,Nat.mul_succ] at k
    simp only [remain,spendable,ask,ite_false]
    omega

theorem all_requests (b : Budget p w s T (Model.inputGraph E) m left)
    {qs : List (Request n)} (l : legal E qs) :
    succeeds p w s T E m left qs := by
  induction qs generalizing E m left with
  | nil => trivial
  | cons q qs ih =>
    rw [legal] at l
    obtain ⟨t,h,e,c,d,z⟩ := first b l.1
    have r := run_exact e (fuel:=spendable T left q) (by omega)
    rw [←supplied] at r
    rw [succeeds]
    unfold spendable at r
    simp only [r]
    exact ⟨c,sized d,bit q z,ih (rest b l.1 e) l.2⟩


theorem checked : Statement := by
  obtain ⟨start,next,C,d,pos,uniform⟩ := Model.verified_planar
  refine ⟨start,next,C,d,pos,?_⟩
  intro n
  obtain ⟨s,T,lo,hi,space,speed,cold⟩ := uniform n
  refine ⟨s,T,lo,hi,space,speed,?_⟩
  intro E nd pl
  have surface := (Planarity.planar_iff_surface _).mp (planar_iff.mp pl)
  obtain ⟨length,⟨t,m,a⟩,all⟩ := cold E nd surface
  obtain ⟨good,init,whole⟩ := all t m a
  refine ⟨length,sized (Model.input_fits lo hi length),?_⟩
  let log := (n+2).log2 + 1
  let cap := C*log^d*(n+2)
  have spent : t ≤ cap := Nat.le_trans (Nat.le_add_right ..)
    (Nat.le_trans (Nat.le_add_right ..) init)
  have result : run start (C*log) s cap 0 (initWords E) = some (t,m) := run_exact a spent
  rw [result]
  refine ⟨init,sized good,fun qs l => all_requests ?_ l⟩
  intro ops ok
  obtain ⟨⟨r,f⟩,safe⟩ := whole ops ((Model.legalMaps_iff _ _).mpr ok)
  obtain ⟨accurate,edit,_⟩ := safe r f
  exact ⟨r,f,accurate,by simpa using edit⟩

end ContractAudit
