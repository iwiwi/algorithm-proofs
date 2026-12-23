module

public import RangeLIS.Problem

@[expose] public section

/-!
Source programs, exact evaluation, and a cost calculus for memoized calls.
-/

namespace RangeLIS

/-- Immutable values. A pair occupies one cell containing two handles.
Equal cells are interned, so copying a subtree copies a single handle. -/
inductive V
  | num (n : Nat)
  | pair (left right : V)

/-- A nonnumeric argument reads as zero in a numeric position. -/
def V.read : V → Nat
  | .num n => n
  | .pair _ _ => 0

/-- A missing child reads as zero. -/
def V.left : V → V
  | .pair a _ => a
  | .num _ => .num 0

/-- The second projection. -/
def V.right : V → V
  | .pair _ b => b
  | .num _ => .num 0

/-- Structural equality is equality of interned handles. -/
def V.same : V → V → Bool
  | .num i, .num j => i == j
  | .pair a b, .pair u v => a.same u && b.same v
  | _, _ => false

/-- Fixed operations on one value or on the two numbers in a pair. -/
inductive Op
  | id | lit (i : Nat) | left | right | isPair
  | add | sub | mul | div | lt | max | eq

/-- Arithmetic uses nonnegative integers, truncated subtraction, and
floor division (zero at divisor zero). Values above cap saturate. -/
def Op.apply (cap : Nat) (o : Op) (x : V) : V :=
  let a := x.left.read
  let b := x.right.read
  match o with
  | .id => x
  | .lit i => .num (min i cap)
  | .left => x.left
  | .right => x.right
  | .isPair => match x with
    | .num _ => .num 0
    | .pair _ _ => .num 1
  | .add => .num (min (a+b) cap)
  | .sub => .num (a-b)
  | .mul => .num (min (a*b) cap)
  | .div => .num (a/b)
  | .lt => .num (if a < b then 1 else 0)
  | .max => .num (Nat.max a b)
  | .eq => .num (if x.left.same x.right then 1 else 0)

/-- A finite, first-order program. Both branches of a fork see
the original argument. A function binds again in its own body. -/
inductive Code
  | op (o : Op)
  | seq (p q : Code)
  | fork (p q : Code)
  | test (p yes no : Code)
  | fn (body : Code)
  | again

/-- Resolve a call to the body supplied here or the current body. -/
inductive Calls (f : Code) : Code → Code → Prop
  | enter (g) : Calls f (.fn g) g
  | repeat : Calls f .again f

/-- The finite map of completed calls, indexed by code and value handles. -/
abbrev Cache := (Code × V) → Option V

/-- No call result is supplied initially. -/
def blank : Cache := fun _ => none

/-- Insert the computed result, leaving every other key unchanged. -/
def Updated (m : Cache) (k : Code × V) (y : V) (m' : Cache) : Prop :=
  m' k = some y ∧ ∀ j, j ≠ k → m' j = m j

/-- Execution with a current function, expression, argument, old cache,
result, new cache and number of executed expression nodes. A test evaluates
just the selected branch. A miss executes the complete body before storing. -/
inductive Run (cap : Nat) : Code → Code → V → Cache → V → Cache → Nat → Prop
  | op : Run cap f (.op o) x m (o.apply cap x) m 1
  | seq : Run cap f p x m y m' i → Run cap f q y m' z m'' j →
      Run cap f (.seq p q) x m z m'' (i+j+1)
  | fork : Run cap f p x m y m' i → Run cap f q x m' z m'' j →
      Run cap f (.fork p q) x m (.pair y z) m'' (i+j+1)
  | yes : Run cap f p x m y m' i → y.read ≠ 0 → Run cap f q x m' z m'' j →
      Run cap f (.test p q r) x m z m'' (i+j+1)
  | no : Run cap f p x m y m' i → y.read = 0 → Run cap f r x m' z m'' j →
      Run cap f (.test p q r) x m z m'' (i+j+1)
  | hit : Calls f p g → m (g,x) = some y → Run cap f p x m y m 1
  | miss : Calls f p g → m (g,x) = none → Run cap g g x m y m' i →
      Updated m' (g,x) y m'' → Run cap f p x m y m'' (i+1)

/-- Linked list encoding of a word. -/
def pack : List Nat → V
  | [] => .num 0
  | x::xs => .pair (.num x) (pack xs)

/-- Query list encoding in the supplied order. -/
def packQ : List Rect → V
  | [] => .num 0
  | q::qs => .pair (.pair (.pair (.num q.l) (.num q.r)) (.pair (.num q.a) (.num q.b))) (packQ qs)

/-- One input comprises the size, permutation and all queries. -/
def input (n : Nat) (A : List Nat) (Q : List Rect) :=
  V.pair (.num n) (.pair (pack A) (packQ Q))

/-- Closed rectangles in the permutation grid. Empty point intersections are allowed. -/
def Legal (n : Nat) (q : Rect) : Prop :=
  1 ≤ q.l ∧ q.l ≤ q.r ∧ q.r ≤ n ∧ 1 ≤ q.a ∧ q.a ≤ q.b ∧ q.b ≤ n

/-- Arithmetic limit, including the internally padded coordinates. -/
def limit (n : Nat) := 1024*(n+1)

/-- The bit length of n+1, always positive. -/
def logN (n : Nat) := 1 + (n+1).log2

/-- Charge a logarithmic dictionary budget per expression, input and output
unit. The input and output trees take fewer than 20(n+1) cells combined.
A stack frame and a constant number of dictionary paths per unit also fit
this budget in words, up to a fixed implementation constant. -/
def charge (n t : Nat) := (20*(n+1) + t) * logN n

end RangeLIS

/-!
A derivation with a list of allowed calls is an analysis of a pure
computation. Cache execution is proved separately. A call list is never
provided to the program.
-/

namespace RangeLIS

abbrev Key := Code × V

deriving instance DecidableEq for V
deriving instance DecidableEq for Op
deriving instance DecidableEq for Code

def put (m : Cache) (k : Key) (y : V) : Cache :=
  fun j => if j = k then some y else m j

theorem put_update (m : Cache) (k : Key) (y : V) : Updated m k y (put m k y) :=
  ⟨by simp [put],fun j ne => by simp [put,ne]⟩

/-- The natural index here counts nodes before sharing. -/
inductive Trace (cap : Nat) (S : Key → Prop) : Code → Code → V → V → Nat → Prop
  | op : Trace cap S f (.op o) x (o.apply cap x) 1
  | seq : Trace cap S f p x y i → Trace cap S f q y z j →
      Trace cap S f (.seq p q) x z (i+j+1)
  | fork : Trace cap S f p x y i → Trace cap S f q x z j →
      Trace cap S f (.fork p q) x (.pair y z) (i+j+1)
  | yes : Trace cap S f p x y i → y.read ≠ 0 → Trace cap S f q x z j →
      Trace cap S f (.test p q r) x z (i+j+1)
  | no : Trace cap S f p x y i → y.read = 0 → Trace cap S f r x z j →
      Trace cap S f (.test p q r) x z (i+j+1)
  | call : Calls f p g → S (g,x) → Trace cap S g g x y i →
      Trace cap S f p x y (i+1)

def Code.nodes : Code → Nat
  | .seq p q | .fork p q => p.nodes + q.nodes + 1
  | .test p q r => p.nodes + q.nodes + r.nodes + 1
  | .fn p => p.nodes + 1
  | _ => 1

variable {S T : Key → Prop} {cap i j : Nat} {f p g : Code} {x y z : V}

theorem Trace.mono (h : Trace cap S f p x y i) (st : ∀ k, S k → T k) :
    Trace cap T f p x y i := by
  induction h with
  | op => exact .op
  | seq _ _ a b => exact .seq a b
  | fork _ _ a b => exact .fork a b
  | yes _ hn _ a b => exact .yes a hn b
  | no _ he _ a b => exact .no a he b
  | call h k _ a => exact .call h (st _ k) a

theorem Trace.unique (h : Trace cap S f p x y i) (k : Trace cap T f p x z j) :
    y = z ∧ i = j := by
  induction h generalizing z j with
  | op => cases k with
    | op => exact ⟨rfl,rfl⟩
    | call c => cases c
  | seq _ _ a b =>
    cases k with
    | seq r s =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b s
      exact ⟨rfl,rfl⟩
    | call c => cases c
  | fork _ _ a b =>
    cases k with
    | fork r s =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b s
      exact ⟨rfl,rfl⟩
    | call c => cases c
  | yes _ ne _ a b =>
    cases k with
    | yes r _ s =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b s
      exact ⟨rfl,rfl⟩
    | no r eq => obtain ⟨rfl,_⟩ := a r; exact False.elim (ne eq)
    | call c => cases c
  | no _ eq _ a b =>
    cases k with
    | no r _ s =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b s
      exact ⟨rfl,rfl⟩
    | yes r ne => obtain ⟨rfl,_⟩ := a r; exact False.elim (ne eq)
    | call c => cases c
  | call c _ _ ih =>
    cases c with
    | enter =>
      cases k with
      | call d _ k =>
        cases d
        obtain ⟨rfl,rfl⟩ := ih k
        exact ⟨rfl,rfl⟩
    | «repeat» =>
      cases k with
      | call d _ k =>
        cases d
        obtain ⟨rfl,rfl⟩ := ih k
        exact ⟨rfl,rfl⟩

def uncached (K : List Key) (m : Cache) :=
  (K.filter fun k => (m k).isNone).length

def Valid (cap : Nat) (m : Cache) : Prop :=
  ∀ k y, m k = some y → ∃ i, Trace cap (fun _ => True) k.1 k.1 k.2 y i

structure Grows (cap : Nat) (m m' : Cache) (t : Nat) : Prop where
  keep : ∀ k y, m k = some y → m' k = some y
  fresh : ∀ k y, m k = none → m' k = some y →
    ∃ i < t, Trace cap (fun _ => True) k.1 k.1 k.2 y i

variable {m m' m'' : Cache} {k : Key} {t : Nat}

theorem Grows.valid (h : Grows cap m m' t) (a : Valid cap m) : Valid cap m' := by
  intro k y hy
  cases h' : m k with
  | none =>
    obtain ⟨i,_,tr⟩ := h.fresh k y h' hy
    exact ⟨i,tr⟩
  | some z =>
    have e := h.keep k z h'
    rw [hy] at e
    cases e
    exact a k _ h'

theorem Grows.combine (h : Grows cap m m' i) (h' : Grows cap m' m'' j) :
    Grows cap m m'' (i+j+1) := by
  refine ⟨fun k y e => h'.keep _ _ (h.keep _ _ e),?_⟩
  intro k y no yes
  cases e : m' k with
  | none =>
    obtain ⟨t,ht,tr⟩ := h'.fresh _ _ e yes
    exact ⟨t,by omega,tr⟩
  | some v =>
    have eq := h'.keep k v e
    rw [yes] at eq
    cases eq
    obtain ⟨t,ht,tr⟩ := h.fresh _ _ no e
    exact ⟨t,by omega,tr⟩

theorem Grows.refl : Grows cap m m i := by
  exact ⟨fun _ _ h => h, fun _ _ h e => False.elim (by rw [h] at e; cases e)⟩

theorem Grows.insert (h : Grows cap m m' i) (no : m (g,x) = none)
    (e : Trace cap S g g x y i) : Grows cap m (put m' (g,x) y) (i+1) := by
  constructor
  · intro k z hz
    by_cases eq : k = (g,x)
    · rw [eq,no] at hz
      cases hz
    · rw [put,ite_eq_right eq]
      exact h.keep _ _ hz
  · intro k z nz hz
    unfold put at hz
    split at hz
    · subst k
      cases hz
      exact ⟨i,Nat.lt_succ_self _,e.mono fun _ _ => trivial⟩
    · obtain ⟨t,ht,tr⟩ := h.fresh _ _ nz hz
      exact ⟨t,by omega,tr⟩

theorem Grows.absent (h : Grows cap m m' i) (no : m (g,x) = none)
    (e : Trace cap S g g x y i) : m' (g,x) = none := by
  cases h' : m' (g,x) with
  | none => rfl
  | some z =>
    obtain ⟨t,ht,tr⟩ := h.fresh _ _ no h'
    have := (e.unique tr).2
    omega

theorem uncached_put (K : List Key) (hk : k ∈ K) (no : m k = none) (y : V) :
    uncached K (put m k y) + 1 ≤ uncached K m := by
  induction K with
  | nil => simp at hk
  | cons j K ih =>
    by_cases e : j = k
    · subst j
      have s : uncached K (put m k y) ≤ uncached K m := by
        clear ih hk
        induction K with
        | nil => exact Nat.le_refl _
        | cons j K ih =>
          unfold uncached at *
          by_cases e : j = k
          · subst j
            simp [show put m k y k = some y by simp [put],no]
            omega
          · simp only [List.filter_cons,show put m k y j = m j by simp [put,e]]
            split <;> (try simp only [List.length_cons]) <;> omega
      unfold uncached at *
      simp [show put m k y k = some y by simp [put],no]
      omega
    · have k' := ih ((List.mem_cons.mp hk).resolve_left (Ne.symm e))
      unfold uncached at *
      simp only [List.filter_cons,show put m k y j = m j by simp [put,e]]
      split <;> (try simp only [List.length_cons]) <;> omega

end RangeLIS

/-! Resolve subexpressions to fixed integer names when compiling the
finite source program. Repeated identical bodies receive the same name.
No scan through the source is performed at run time. -/

namespace RangeLIS.RAM

def listing : Code → List Code
  | .op o => [.op o]
  | .seq a b => .seq a b :: (listing a ++ listing b)
  | .fork a b => .fork a b :: (listing a ++ listing b)
  | .test a b c => .test a b c :: (listing a ++ listing b ++ listing c)
  | .fn g => .fn g :: listing g
  | .again => [.again]

def symbol (L : List Code) (g : Code) := L.idxOf g
def InBook (L : List Code) (g : Code) := listing g ⊆ L

variable {L : List Code} {g f p q r : Code}

theorem InBook.mem (h : InBook L p) : p ∈ L := h (by cases p <;> simp [listing])
theorem InBook.lt (h : InBook L p) : symbol L p < L.length := List.idxOf_lt_length_iff.mpr h.mem

theorem InBook.distinct (h : InBook L p) (k : InBook L q) (eq : symbol L p = symbol L q) : p = q := by
  have a : L[symbol L p]? = some p :=
    (List.getElem?_eq_getElem h.lt).trans (congrArg some (List.getElem_idxOf h.lt))
  have b : L[symbol L q]? = some q :=
    (List.getElem?_eq_getElem k.lt).trans (congrArg some (List.getElem_idxOf k.lt))
  rw [eq,b] at a
  exact (Option.some.inj a).symm

theorem InBook.seq (h : InBook L (.seq p q)) : InBook L p ∧ InBook L q := by
  have s : listing p ++ listing q ⊆ L := fun _ m => h (List.mem_cons_of_mem _ m)
  exact List.append_subset.mp s

theorem InBook.fork (h : InBook L (.fork p q)) : InBook L p ∧ InBook L q := by
  have s : listing p ++ listing q ⊆ L := fun _ m => h (List.mem_cons_of_mem _ m)
  exact List.append_subset.mp s

theorem InBook.test (h : InBook L (.test p q r)) : InBook L p ∧ InBook L q ∧ InBook L r := by
  have s : listing p ++ listing q ++ listing r ⊆ L := fun _ m => h (List.mem_cons_of_mem _ m)
  rw [List.append_assoc,List.append_subset,List.append_subset] at s
  exact s

theorem InBook.call (h : InBook L p) (frame : InBook L f) (c : Calls f p g) : InBook L g := by
  cases c with
  | enter => exact fun _ m => h (List.mem_cons_of_mem _ m)
  | «repeat» => exact frame

end RangeLIS.RAM

/-!
Replay in a cold memoizing evaluator. The potential charges one copy of
the finite code for each still absent entry in the analysis list.
-/

namespace RangeLIS

variable {f p g : Code} {x y : V} {i cap : Nat} {K : List Key}

theorem Code.positive (p : Code) : 1 ≤ p.nodes := by
  cases p <;> simp [nodes]

theorem Calls.bound (h : Calls f p g) {s} (hf : f.nodes ≤ s) (hp : p.nodes ≤ s) :
    g.nodes ≤ s := by
  cases h
  · rw [Code.nodes] at hp
    omega
  · exact hf

theorem Trace.replay (h : Trace cap (· ∈ K) f p x y i)
    {s : Nat} (hf : f.nodes ≤ s) (hp : p.nodes ≤ s)
    {m : Cache} (vm : Valid cap m) :
    ∃ m' t, Run cap f p x m y m' t ∧ Grows cap m m' i ∧
      t + uncached K m' * s ≤ p.nodes + uncached K m * s := by
  induction h generalizing m with
  | op => exact ⟨m,1,.op,.refl,Nat.le_refl _⟩
  | seq _ _ a b =>
    rw [Code.nodes] at hp
    obtain ⟨m',i,r,gr,cr⟩ := a hf (by omega) vm
    obtain ⟨m'',j,t,gt,ct⟩ := b hf (by omega) (gr.valid vm)
    exact ⟨_,_,.seq r t,gr.combine gt,by rw [Code.nodes]; omega⟩
  | fork _ _ a b =>
    rw [Code.nodes] at hp
    obtain ⟨m',i,r,gr,cr⟩ := a hf (by omega) vm
    obtain ⟨m'',j,t,gt,ct⟩ := b hf (by omega) (gr.valid vm)
    exact ⟨_,_,.fork r t,gr.combine gt,by rw [Code.nodes]; omega⟩
  | yes _ ne _ a b =>
    rw [Code.nodes] at hp
    obtain ⟨m',i,r,gr,cr⟩ := a hf (by omega) vm
    obtain ⟨m'',j,t,gt,ct⟩ := b hf (by omega) (gr.valid vm)
    exact ⟨_,_,.yes r ne t,gr.combine gt,by rw [Code.nodes]; omega⟩
  | no _ eq _ a b =>
    rw [Code.nodes] at hp
    obtain ⟨m',i,r,gr,cr⟩ := a hf (by omega) vm
    obtain ⟨m'',j,t,gt,ct⟩ := b hf (by omega) (gr.valid vm)
    exact ⟨_,_,.no r eq t,gr.combine gt,by rw [Code.nodes]; omega⟩
  | @call f p g x y i h mem e ih =>
    have small := h.bound hf hp
    have pos := Code.positive p
    cases look : m (g,x) with
    | some z =>
      obtain ⟨_,tr⟩ := vm _ _ look
      obtain ⟨rfl,_⟩ := e.unique tr
      exact ⟨m,1,.hit h look,.refl,by omega⟩
    | none =>
      obtain ⟨m',t,run,grow,time⟩ := ih small small vm
      have dec := Nat.mul_le_mul_right s (uncached_put K mem (grow.absent look e) y)
      rw [Nat.add_mul,Nat.one_mul] at dec
      exact ⟨_,_,.miss h look run (put_update ..),grow.insert look e,by omega⟩

theorem Trace.cold (h : Trace cap (· ∈ K) p p x y i) :
    ∃ m t, Run cap p p x blank y m t ∧ t ≤ (K.length+1) * p.nodes := by
  have v : Valid cap blank := by simp [Valid,blank]
  obtain ⟨m,t,r,_,time⟩ := h.replay (Nat.le_refl _) (Nat.le_refl _) v
  have b : uncached K blank ≤ K.length := List.length_filter_le _ _
  have := Nat.mul_le_mul_right p.nodes b
  exact ⟨m,t,r,by rw [Nat.succ_mul]; omega⟩

end RangeLIS

/-!
An estimate outside a designated list of calls. Estimates add under
composition. Discharging the list pays its length once for the whole run.
-/

namespace RangeLIS

structure Budget where
  cap : Nat
  shared : List Key := []

def Work (b : Budget) (f p : Code) (x y : V) (t : Nat) : Prop :=
  ∃ K : List Key, K.length ≤ t ∧ ∃ i, Trace b.cap (fun k => k ∈ b.shared ∨ k ∈ K) f p x y i

variable {b : Budget} {f p q r g : Code} {x y z : V} {u t v : Nat}

namespace Work

theorem weaken (h : Work b f p x y t) (ht : t ≤ u) : Work b f p x y u := by
  obtain ⟨K,k,h⟩ := h
  exact ⟨K,Nat.le_trans k ht,h⟩

theorem change {c : Budget} (h : Work b f p x y t) (e : b.cap = c.cap)
    (sub : ∀ k ∈ b.shared, k ∈ c.shared) : Work c f p x y t := by
  obtain ⟨K,k,i,d⟩ := h
  rw [e] at d
  exact ⟨K,k,i,d.mono fun j hj => Or.imp (sub j) id hj⟩

theorem pay (K : List Key) (h : Work ⟨b.cap,K++b.shared⟩ f p x y t) :
    Work b f p x y (K.length+t) := by
  obtain ⟨L,l,i,d⟩ := h
  refine ⟨K++L,by rw [List.length_append]; omega,i,d.mono ?_⟩
  intro j hj
  simp only [List.mem_append] at hj ⊢
  rcases hj with (h|h)|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h)

theorem combine {p' : Code} {x' y' z' : V}
    (h : Work b f p x y t) (k : Work b f q x' y' u)
    (join : ∀ S i j, Trace b.cap S f p x y i → Trace b.cap S f q x' y' j →
      Trace b.cap S f p' z z' (i+j+1)) :
    Work b f p' z z' (t+u) := by
  obtain ⟨K,l,i,h⟩ := h
  obtain ⟨L,m,j,k⟩ := k
  refine ⟨K++L,by rw [List.length_append]; omega,i+j+1,join _ _ _ (h.mono ?_) (k.mono ?_)⟩
  · exact fun _ hm => hm.imp id (fun a => List.mem_append.mpr (.inl a))
  · exact fun _ hm => hm.imp id (fun a => List.mem_append.mpr (.inr a))

theorem op (o : Op) : Work b f (.op o) x (o.apply b.cap x) 0 :=
  ⟨[],Nat.le_refl _,1,.op⟩

theorem seq (h : Work b f p x y t) (k : Work b f q y z u) :
    Work b f (.seq p q) x z (t+u) :=
  h.combine k fun _ _ _ => Trace.seq

theorem fork (h : Work b f p x y t) (k : Work b f q x z u) :
    Work b f (.fork p q) x (.pair y z) (t+u) :=
  h.combine k fun _ _ _ => Trace.fork

theorem yes (h : Work b f p x y t) (ne : y.read ≠ 0) (k : Work b f q x z u) :
    Work b f (.test p q r) x z (t+u) :=
  h.combine k fun _ _ _ a => Trace.yes a ne

theorem no (h : Work b f p x y t) (e : y.read = 0) (k : Work b f r x z u) :
    Work b f (.test p q r) x z (t+u) :=
  h.combine k fun _ _ _ a => Trace.no a e

theorem enter (h : Work b g g x y t) : Work b f (.fn g) x y (t+1) := by
  obtain ⟨K,l,i,d⟩ := h
  exact ⟨(g,x)::K, Nat.succ_le_succ l, i+1,
    .call (.enter _) (.inr (List.mem_cons_self ..))
      (d.mono fun _ k => k.imp id (List.mem_cons_of_mem _))⟩

theorem free (h : Work b g g x y t) (k : (g,x) ∈ b.shared) :
    Work b f (.fn g) x y t := by
  obtain ⟨K,l,i,d⟩ := h
  exact ⟨K,l,i+1,.call (.enter _) (.inl k) d⟩

theorem again (h : Work b f (.fn g) x y t) : Work b g .again x y t := by
  obtain ⟨K,l,i,d⟩ := h
  cases d with
  | call c hm d =>
    cases c
    exact ⟨K,l,_,.call .repeat hm d⟩

theorem reframe (h : Work b f (.fn g) x y t) : Work b r (.fn g) x y t := by
  obtain ⟨K,l,i,d⟩ := h
  cases d with
  | call c hm d =>
    cases c
    exact ⟨K,l,_,.call (.enter _) hm d⟩

theorem cold {cap : Nat} (h : Work ⟨cap,[]⟩ p p x y t) :
    ∃ m j, Run cap p p x blank y m j ∧ j ≤ (t+1)*p.nodes := by
  obtain ⟨K,l,i,d⟩ := h
  have r : Trace cap (· ∈ K) p p x y i :=
    d.mono fun _ h => h.resolve_left (by simp)
  obtain ⟨m,j,e,c⟩ := r.cold
  exact ⟨m,j,e,Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.succ_le_succ l))⟩

end Work

end RangeLIS

/-! Small abbreviations for building and verifying first-order programs. -/

namespace RangeLIS

namespace Code
def arg : Code := .op .id
def lit (n : Nat) : Code := .op (.lit n)
def L (p : Code) : Code := .seq p (.op .left)
def R (p : Code) : Code := .seq p (.op .right)
def tag (p : Code) : Code := .seq p (.op .isPair)
def bin (o : Op) (p q : Code) : Code := .seq (.fork p q) (.op o)
def plus := bin .add
def minus := bin .sub
def times := bin .mul
def quot := bin .div
def less := bin .lt
def larger := bin .max

/-- Bind the value of p alongside the current argument. -/
def keep (p q : Code) : Code := .seq (.fork p arg) q

end Code

open Code
variable {b : Budget} {f g p q r s : Code} {x y z : V} {t u i j : Nat}

abbrev Wire (b : Budget) (f p : Code) (x y : V) := Work b f p x y 0

namespace Work

theorem same (b : Budget) (f : Code) (x : V) : Wire b f arg x x := op .id

theorem lit (h : i ≤ b.cap) : Wire b f (.lit i) x (.num i) := by
  have k : (.lit i : Op).apply b.cap x = .num i := by simp [Op.apply,Nat.min_eq_left h]
  exact k ▸ (op (.lit i) (b := b) (f := f) (x := x))

theorem zero : Wire b f (.lit 0) x (.num 0) := lit (Nat.zero_le _)

theorem L (a : Work b f p x y t) : Work b f p.L x y.left t :=
  a.seq (op .left)

theorem R (a : Work b f p x y t) : Work b f p.R x y.right t :=
  a.seq (op .right)

theorem left (a : Work b f p x (.pair y z) t) : Work b f p.L x y t := a.L
theorem right (a : Work b f p x (.pair y z) t) : Work b f p.R x z t := a.R

theorem out (h : Work b f p x y t) (eq : y = z) : Work b f p x z t :=
  eq ▸ h

theorem use (a : Wire b f p x y) (k : Work b f q y z t) :
    Work b f (.seq p q) x z t := by simpa using a.seq k

theorem keep (a : Work b f p x y t) (k : Work b f q (.pair y x) z u) :
    Work b f (Code.keep p q) x z (t+u) :=
  (a.fork (same ..)).seq k

theorem plus (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j))
    (h : i+j ≤ b.cap) : Wire b f (p.plus q) x (.num (i+j)) := by
  apply ((a.fork d).seq (op .add)).out
  change V.num (min (i+j) b.cap) = _
  rw [Nat.min_eq_left h]

theorem minus (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j)) :
    Wire b f (p.minus q) x (.num (i-j)) :=
  (a.fork d).seq (op .sub)

theorem times (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j))
    (h : i*j ≤ b.cap) : Wire b f (p.times q) x (.num (i*j)) := by
  apply ((a.fork d).seq (op .mul)).out
  change V.num (min (i*j) b.cap) = _
  rw [Nat.min_eq_left h]

theorem quot (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j)) :
    Wire b f (p.quot q) x (.num (i/j)) :=
  (a.fork d).seq (op .div)

theorem larger (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j)) :
    Wire b f (p.larger q) x (.num (max i j)) :=
  (a.fork d).seq (op .max)

theorem lt (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j))
    (cmp : i < j) (h : Work b f r x y t) :
    Work b f (.test (p.less q) r s) x y t := by
  have k := ((a.fork d).seq (op .lt)).yes (r := s) (by
    change (if i < j then 1 else 0) ≠ 0
    rw [ite_eq_left cmp]
    decide) h
  simpa [Code.less,Code.bin] using k

theorem ge (a : Wire b f p x (.num i)) (d : Wire b f q x (.num j))
    (cmp : j ≤ i) (h : Work b f s x y t) :
    Work b f (.test (p.less q) r s) x y t := by
  have k := ((a.fork d).seq (op .lt)).no (q := r) (by
    change (if i < j then 1 else 0) = 0
    rw [ite_eq_right (Nat.not_lt.mpr cmp)]) h
  simpa [Code.less,Code.bin] using k

theorem node (a : Wire b f p x (.pair y z)) {v : V} (h : Work b f q x v t) :
    Work b f (.test p.tag q r) x v t := by
  simpa [Code.tag] using (a.seq (op .isPair)).yes (r := r) (by
    change (1 : Nat) ≠ 0
    decide) h

theorem atom (a : Wire b f p x (.num i)) (h : Work b f r x y t) :
    Work b f (.test p.tag q r) x y t := by
  simpa [Code.tag] using (a.seq (op .isPair)).no (q := q) rfl h

theorem nz (a : Wire b f p x (.num i)) (pos : i ≠ 0) (h : Work b f q x y t) :
    Work b f (.test p q r) x y t := by simpa using a.yes (r := r) pos h

theorem iszero (a : Wire b f p x (.num 0)) (h : Work b f r x y t) :
    Work b f (.test p q r) x y t := by simpa using a.no (q := q) rfl h

end Work

theorem Work.subtract {p q r : Code} {x : V} {i j u t : Nat}
    (h : Work b p q x (.num i) t) (k : Work b p r x (.num j) u) :
    Work b p (q.minus r) x (.num (i-j)) (t+u) := (h.fork k).seq (Work.op .sub)

end RangeLIS

/-! Exact equality of two interned handles. -/

namespace RangeLIS

def Code.equal := Code.bin .eq

open Code

variable {b : Budget} {f p q r u : Code} {x m k j v y : V} {t s : Nat}

theorem V.same_iff (x y : V) : x.same y = true ↔ x = y := by
  induction x generalizing y with
  | num i => cases y <;> simp [same]
  | pair a d ia id => cases y <;> simp [same,ia,id]

theorem Work.equal (a : Wire b f p x m) (d : Wire b f q x k) (eq : m = k)
    (h : Work b f r x y t) : Work b f (.test (p.equal q) r u) x y t := by
  have z := (a.fork d).seq (Work.op .eq)
  have v : (Op.eq.apply b.cap (.pair m k)).read ≠ 0 := by
    change (if m.same k then 1 else 0) ≠ 0
    rw [ite_eq_left ((V.same_iff _ _).mpr eq)]
    decide
  exact (z.yes v h).weaken (by omega)

theorem Work.different (a : Wire b f p x m) (d : Wire b f q x k) (ne : m ≠ k)
    (h : Work b f u x y t) : Work b f (.test (p.equal q) r u) x y t := by
  have z := (a.fork d).seq (Work.op .eq)
  have v : (Op.eq.apply b.cap (.pair m k)).read = 0 := by
    change (if m.same k then 1 else 0) = 0
    rw [ite_eq_right (fun e => ne ((V.same_iff _ _).mp e))]
  exact (z.no v h).weaken (by omega)

end RangeLIS
